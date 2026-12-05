import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction

/-! # Regular parameters in the relative parameter space

For a presented parabolic `P` of a connected reductive group `G` over a number field, every
regularity threshold `R` is exceeded by a real parameter of `P` in the relative parameter space,
the real parameters that vanish on the split component of `G`. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme RestrictionSplitCentre Langlands.Plancherel Langlands.LinearAlgebra

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)

local notation "T₀" => canonicalTorus F G
local notation "i₀" => canonicalComponent F G
local notation "hi₀" => isSplitComponent_canonicalComponent F G

/-- The `R`-regular real parameters of `P` in the relative parameter space: real parameters
`x` of `P` vanishing on the split component of `G` whose complexification is `R`-regular,
that is, `R < B(x|_A, α)` for every root `α` of `A` in the unipotent radical. -/
def relativeRegularParameters (R : ℝ) : Set (RealCharacterParameter F P) :=
  {x | x ∈ relativeParameterSpace (F := F) p ∧
    r.IsRegularParameter hA hT R (realToComplexParameter P x)}

omit [NumberField F] [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem isClosedSubgroup_identity : IsClosedSubgroup (𝟙 G) := by
  change IsClosedImmersion (𝟙 G.X.left)
  infer_instance

omit [NumberField F] in
private theorem parameterRealPart_realToComplexParameter' (x : RealCharacterParameter F P) :
    parameterRealPart F P (realToComplexParameter P x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul t χ => simp [realToComplexParameter_tmul]
  | add x y hx hy => simp [hx, hy]

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left] in
include r in
private theorem realParameterRestriction_surjective' :
    Function.Surjective (realParameterRestriction (F := F) (a ≫ l)) := by
  have hl := r.isCompatible.levi
  have ha := r.isCompatible.splitComponent
  let f := (characterRestrict (a ≫ l)).toIntLinearMap
  have hf : Function.Surjective (f.baseChange ℚ) := by
    have hs₁ := LinearMap.baseChange_surjective ℚ
      (g := (characterRestrict l).toIntLinearMap) hl.characterRestrict_bijective.surjective
    have hs₂ := ha.rationalCharacterRestrictRat_surjective hl.isConnectedReductive
    change Function.Surjective (((characterRestrict (a ≫ l)).toIntLinearMap).baseChange ℚ)
    rw [characterRestrict_comp]
    change Function.Surjective (((characterRestrict a).toIntLinearMap.comp
      (characterRestrict l).toIntLinearMap).baseChange ℚ)
    rw [LinearMap.baseChange_comp]
    exact hs₂.comp hs₁
  intro y
  obtain ⟨x, hx⟩ := (LinearMap.baseChange_surjective ℝ hf)
    ((rationalRealTensorEquiv (characterLattice A)).symm y)
  refine ⟨rationalRealTensorEquiv (rationalCharacters P) x, ?_⟩
  have hnat := LinearMap.congr_fun (rationalRealTensorEquiv_naturality f) x
  change (rationalRealTensorEquiv (characterLattice A)) ((f.baseChange ℚ).baseChange ℝ x) =
    (f.baseChange ℝ) (rationalRealTensorEquiv (rationalCharacters P) x) at hnat
  change (f.baseChange ℝ) (rationalRealTensorEquiv (rationalCharacters P) x) = y
  rw [← hnat, hx, LinearEquiv.apply_symm_apply]

variable [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]

/-- **Regular relative parameters exist.** For every threshold `R` some real parameter of `P`
in the relative parameter space is `R`-regular. -/
theorem relativeRegularParameters_nonempty (R : ℝ) :
    (relativeRegularParameters r hA hT R).Nonempty := by
  classical
  have hT₀ : IsSplitTorus (T₀).toGrp := (hi₀).isCentralSplitTorus.isSplitSubtorus.1
  have hc₀ : IsCentral i₀ := (hi₀).isCentralSplitTorus.isCentral
  -- The split component of `G` factors through the split component `A` of the Levi.
  let t : T₀ ⟶ A := r.intermediateSplitComponentFactor (𝟙 G) isClosedSubgroup_identity
    (l ≫ p) (Category.comp_id _) i₀ hc₀ hT₀
  have ht : CommGroupScheme.groupHom t ≫ a ≫ l ≫ p = i₀ :=
    r.intermediateSplitComponentFactor_comp (𝟙 G) isClosedSubgroup_identity
      (l ≫ p) (Category.comp_id _) i₀ hc₀ hT₀
  have hlift : splitCentreParabolicLift r = CommGroupScheme.groupHom t ≫ a ≫ l := by
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_mono p.hom.hom.left).mp
    change (splitCentreParabolicLift r ≫ p).hom.hom.left =
      (CommGroupScheme.groupHom t ≫ a ≫ l ≫ p).hom.hom.left
    rw [splitCentreParabolicLift_comp, ht]
  -- Restricted roots vanish on the split component of `G`.
  have hcentral : IsCentral (CommGroupScheme.groupHom (t ≫ r.data.f) ≫ r.data.i) := by
    have h : CommGroupScheme.groupHom (t ≫ r.data.f) ≫ r.data.i = i₀ := by
      change CommGroupScheme.groupHom t ≫ CommGroupScheme.groupHom r.data.f ≫ r.data.i = i₀
      rw [r.isCompatible.factor_comp]
      exact ht
    rw [h]
    exact hc₀
  let W : Submodule ℝ (RealTorusSpace.Vstar A) :=
    LinearMap.ker (rationalCharacterRestrictReal (CommGroupScheme.groupHom t))
  have hroot (β : characterLattice r.data.T) (hβ : β ∈ relativeRoots r.data.i) :
      ((1 : ℝ) ⊗ₜ[ℤ] (r.data.f ≫ β) : RealTorusSpace.Vstar A) ∈ W := by
    have h0 : (t ≫ r.data.f) ≫ β = 0 :=
      root_restrict_eq_zero_of_isCentral r.data.i (t ≫ r.data.f) hT₀ hcentral hβ
    change (1 : ℝ) ⊗ₜ[ℤ] (t ≫ r.data.f ≫ β) = 0
    rw [← Category.assoc, h0, TensorProduct.tmul_zero]
  -- The Weyl-induced form is positive definite, hence nondegenerate on `W`.
  let : Module.Finite ℤ (characterLattice A) := hA.finite_characterLattice
  let : FiniteDimensional ℝ (RealTorusSpace.Vstar A) :=
    inferInstanceAs (Module.Finite ℝ (ℝ ⊗[ℤ] characterLattice A))
  let B := weylInducedCharacterForm hA hT r.data.f r.data.i
  have hpos : ∀ x : W, x ≠ 0 → 0 < B.restrict W x x := fun x hx =>
    weylInducedCharacterForm_pos hA hT r.data.f r.data.i (fun h => hx (Subtype.ext h))
  have hBW : (B.restrict W).Nondegenerate := by
    constructor
    · intro x hx
      by_contra h
      exact (ne_of_gt (hpos x h)) (hx x)
    · intro x hx
      by_contra h
      exact (ne_of_gt (hpos x h)) (hx x)
  let s := max R 0 + 1
  obtain ⟨w, hw⟩ := ((B.restrict W).toDual hBW).surjective
    (s • (r.splitComponentEvaluation ∘ₗ W.subtype))
  obtain ⟨u, hu⟩ := realParameterRestriction_surjective' r w.val
  refine ⟨u, ?_, ?_⟩
  · rw [relativeParameterSpace_eq_ker_centralRestriction r, LinearMap.mem_ker, hlift,
      realCharacterParameterPullback_comp, LinearMap.comp_apply]
    change rationalCharacterRestrictReal (CommGroupScheme.groupHom t)
      (realParameterRestriction (a ≫ l) u) = 0
    rw [hu]
    exact w.2
  · rintro α ⟨hne, β, hβ, rfl⟩
    have hroot' := (r.restrict_positive_eq_zero_or_mem hβ).resolve_left hne
    have hone : (1 : ℤ) ≤ latticePairing A (r.data.f ≫ β) r.splitComponentCocharacter := by
      have hpos := hroot'.2
      omega
    have hone' : (1 : ℝ) ≤ latticePairing A (r.data.f ≫ β) r.splitComponentCocharacter := by
      exact_mod_cast hone
    have hs : 0 ≤ s := (le_max_right R 0).trans (le_add_of_nonneg_right zero_le_one)
    have hW := hroot β (positiveRelativeRoots_subset_relativeRoots _ _ hβ)
    have hval := LinearMap.congr_fun hw ⟨_, hW⟩
    rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.restrict_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, r.splitComponentEvaluation_tmul, one_mul,
      smul_eq_mul] at hval
    change R < B (realParameterRestriction (a ≫ l) (parameterRealPart F P
      (realToComplexParameter P u))) ((1 : ℝ) ⊗ₜ[ℤ] (r.data.f ≫ β))
    rw [parameterRealPart_realToComplexParameter', hu]
    rw [show B w.val ((1 : ℝ) ⊗ₜ[ℤ] (r.data.f ≫ β)) = s * _ from hval]
    calc
      R < s := (le_max_left R 0).trans_lt (lt_add_of_pos_right _ zero_lt_one)
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hone' hs

end Langlands.Global.AdelicGroupPoints
