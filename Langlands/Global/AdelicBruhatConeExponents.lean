import Langlands.Global.AdelicBruhatSplitLogPairing
import Langlands.Global.AdelicBruhatStrictRootCoefficients
import Langlands.Global.AdelicRelativeExponentAxis
import Langlands.Global.AdelicSiegelConeExponentBound
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSigns
import Langlands.Global.AdelicStandardRootFunctional

/-! # Real cone coefficients of proper-source Bruhat labels -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints RealTorusSpace AdelicSiegelFactors PositiveRealTorus
  Langlands.Aubert.General.RationalPointFamily Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)

local notation "Root" => SimpleRoot fam.i fam.ν
local notation "Δc" => ComplementarySimpleRoot fam J
local notation "Q" => fam.P J

omit [NumberField F] in
/-- The transported roots of the source intersection belong to the positive monoid of the
full target Levi. Their contribution vanishes on the full target split component. -/
private theorem weylRoot_mem_closure_of_sourceIndex (w : b.Index)
    (α : characterLattice fam.T) (hα : α ∈ (b.sourceIndex w).val) :
    schemeWeylCharacterAction fam.i w.val α ∈ AddSubmonoid.closure J.val := by
  let source := fam.simpleRootsOfIndex I
  let target := fam.simpleRootsOfIndex J
  let a : Root := ⟨α, (b.sourceIndex w).property hα⟩
  have ha : a ∈ intersectionSubset b.system target source w.val :=
    (val_mem_rootSet fam.i fam.ν _ a).mp hα
  have hwα : schemeWeylCharacterAction fam.i w.val α ∈ positiveRelativeRoots fam.i fam.ν :=
    (b.realizes.2.2.1 w.val a).mp
      (((minimalityLengthCriterion_proof b.system) target source w.val).mp w.property |>.2 a
        (intersectionSubset_subset b.system target source w.val ha))
  have hQ : rootSet fam.i fam.ν target = J.val :=
    congrArg Subtype.val (fam.indexOfSimpleRoots_simpleRootsOfIndex J)
  obtain ⟨ζ, hζ, _, _⟩ := (fam.isCompatible J).realization
  have hζ' : IsStandardCocharacter fam.i fam.ν (rootSet fam.i fam.ν target) ζ := hQ ▸ hζ
  exact (hζ.pairing_eq_zero_iff_mem_closure fam.i fam.ν hwα).mp
    ((b.realizes.mem_intersectionSubset_iff_pairing_eq_zero fam.generic hζ' w.val a).mp ha).2

set_option maxHeartbeats 1500000 in
/-- The real pairing of the normalized affine label of a proper-source cell is a fixed
nonpositive combination of complementary simple-root logarithms with a negative coefficient. -/
theorem exists_cone_coefficients_targetSplitWeylParameter
    [Fintype Root] [Fintype Δc] (w : b.Index) [Fintype (b.ProperSourceRoot w)]
    (hw : b.sourceIndex w ≠ I) (mu : ComplexCharacterParameter F (fam.P (b.sourceIndex w)))
    (hmu : fam.HasNegativeRelativeExponentCoefficients I (b.sourceIndex w) mu)
    {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T) :
    ∃ c : Δc → ℝ, (∀ α, c α ≤ 0) ∧ (∃ α, c α < 0) ∧
      ∀ (x : RealCharacterParameter F (fam.P I)) (a : intrinsicSubgroup F T₀)
        (y : fam.positiveSplitComponent J),
        map F Q G (fam.p J) y.val = positiveMap F G fam.T fam.i T₀ j a →
        realParameterPairing F Q (parameterRealPart F Q
          (b.targetWeylParameter w (imaginaryParameter F (fam.P I) x) +
            b.targetSplitWeylParameter w mu)) (characterLog F Q y.val) =
          ∑ α : Δc, c α * logNormHom F T₀ a.val (j ≫ α.val.val) := by
  classical
  obtain ⟨d, hd, hsource⟩ := hmu
  obtain ⟨c, hnonpos, ⟨β, hβJ, hβneg⟩, hcoeff⟩ := b.bruhatStrictRootCoefficient w hw d hd
  refine ⟨fun α => c α.val, fun α => hnonpos α.val, ⟨⟨β, hβJ⟩, hβneg⟩, ?_⟩
  intro x a y hy
  let t := map F T₀.toGrp fam.T.toGrp (CommGroupScheme.groupHom j) a.val
  have hyt : map F Q G (fam.p J) y.val = map F fam.T.toGrp G fam.i t := by
    rw [hy]
    change map F T₀.toGrp G (CommGroupScheme.groupHom j ≫ fam.i) a.val =
      map F fam.T.toGrp G fam.i t
    rw [map_comp_apply_of_hom]
  let H : characterLattice fam.T →+ ℝ := characterLog F fam.T.toGrp t
  have hJ (α : characterLattice fam.T) (hα : α ∈ J.val) : H α = 0 := by
    obtain ⟨s, _, hs⟩ := y.property
    change map F (fam.A J).toGrp Q (fam.a J ≫ fam.l J) s = y.val at hs
    have hsame : map F (fam.A J).toGrp G (fam.a J ≫ fam.l J ≫ fam.p J) s =
        map F fam.T.toGrp G fam.i t := by
      rw [← Category.assoc, map_comp_apply_of_hom, hs]
      exact hyt
    change characterLog F fam.T.toGrp t α = 0
    rw [← fam.characterLog_splitComponent_restrict_of_same_image J s t hsame α]
    let logS : characterLattice (fam.A J) →+ ℝ := characterLog F (fam.A J).toGrp s
    change logS (fam.f J ≫ α) = 0
    rw [fam.selectedRoot_restrict_splitComponent_eq_zero J hα, map_zero]
  have hlog (α : characterLattice fam.T) :
      H α = logNormHom F T₀ a.val (j ≫ α) := by
    change characterLog F fam.T.toGrp t α = _
    dsimp only [t]
    rw [characterLog_map]
    rfl
  let eval : Vstar fam.T →ₗ[ℝ] ℝ :=
    ((realParameterPairing F fam.T.toGrp).flip (characterLog F fam.T.toGrp t)).comp
      (relativeWeylRealCharacterAction fam.i w.val).toLinearMap
  let param := fam.chamberEmbedding (b.sourceIndex w)
    (parameterRealPart F (fam.P (b.sourceIndex w)) mu)
  let sourceRoots : Vstar fam.T := ∑ α : b.ProperSourceRoot w, d α ⊗ₜ[ℤ] α.val.val
  have hker : param - sourceRoots ∈ LinearMap.ker
      (rationalCharacterRestrictReal (CommGroupScheme.groupHom (fam.f (b.sourceIndex w)))) := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr hsource
  rw [fam.ker_restrictReal_splitComponent] at hker
  have hclosure {χ : characterLattice fam.T} (hχ : χ ∈ AddSubmonoid.closure J.val) : H χ = 0 := by
    induction hχ using AddSubmonoid.closure_induction with
    | mem χ hχ => exact hJ χ hχ
    | zero => exact map_zero H
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  have hspan : Submodule.span ℝ ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) ''
      (b.sourceIndex w).val) ≤ LinearMap.ker eval := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    have hzero := hclosure (b.weylRoot_mem_closure_of_sourceIndex w α hα)
    change (1 : ℝ) ⊗ₜ[ℤ] α ∈ LinearMap.ker eval
    rw [LinearMap.mem_ker]
    change realParameterPairing F fam.T.toGrp
      (relativeWeylRealCharacterAction fam.i w.val ((1 : ℝ) ⊗ₜ[ℤ] α))
      (characterLog F fam.T.toGrp t) = 0
    rw [relativeWeylRealCharacterAction_tmul]
    change (1 : ℝ) * H (schemeWeylCharacterAction fam.i w.val α) = 0
    rw [hzero, mul_zero]
  have heval : eval param = eval sourceRoots := by
    have h := LinearMap.mem_ker.mp (hspan hker)
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  rw [map_add, b.parameterRealPart_targetWeylParameter_eq_zero w
    (parameterRealPart_imaginaryParameter x), zero_add, b.bruhatSplitLogPairing w mu y t hyt]
  change eval param = _
  rw [heval]
  dsimp only [eval, sourceRoots, LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_coe]
  simp only [map_sum, LinearMap.sum_apply, relativeWeylRealCharacterAction_tmul]
  change (∑ α : b.ProperSourceRoot w, d α * H (schemeWeylCharacterAction fam.i w.val α.val.val)) = _
  rw [hcoeff H]
  simp_rw [← hlog]
  rw [← Finset.sum_subtype (p := fun α : Root => α.val ∉ J.val)
    (Finset.univ.filter (fun α : Root => α.val ∉ J.val)) (by simp) (fun α => c α * H α.val)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro α _ hα
  have hαJ : α.val ∈ J.val := by
    by_contra h
    exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [hJ α.val hαJ, mul_zero]

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
