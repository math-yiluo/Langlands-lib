import Langlands.Endoscopy.CoTempered.BlockOrders
import Langlands.Endoscopy.CoTempered.BlockForm
import Langlands.GroupScheme.Reductive.GeneralLinearRoots
import Langlands.GroupScheme.GeneralLinearSmoothProof
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Torus.WeightRestriction
import Langlands.Representation.Plancherel.ParabolicPointIntertwiningRegion

/-! # The strict convergence chamber for two changes of flag -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
namespace Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders

universe u
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type u} [Field F] {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {n : ℕ}
  (f : A ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{u} (Fin n)))

/-- The restriction to the split component of a coordinate of the diagonal torus. -/
def matrixWeight (i : Fin n) : characterLattice A :=
  f ≫ (splitTorus.characterLatticeEquiv F (ULift.{u} (Fin n))).symm (Pi.single (ULift.up i) 1)

/-- Restriction of a diagonal coordinate reads off the corresponding
integer exponent of a cocharacter. -/
theorem matrixWeight_pair (ν : cocharacterLattice A) (i : Fin n) :
    latticePairing A (matrixWeight f i) ν =
      splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin n)) (ν ≫ f) (ULift.up i) := by
  classical
  unfold matrixWeight
  rw [latticePairing_apply, ← Category.assoc, ← latticePairing_apply,
    splitTorus.latticePairing_eq_sum, AddEquiv.apply_symm_apply]
  simp [Pi.single_apply]

/-- A faithful matrix embedding and a diagonalization on the split component
suffice to detect every relative root by a pair of coordinates. -/
theorem exists_weight_difference (e : A.toGrp ⟶ G) (split : IsSplitTorus A.toGrp)
    (ρ : G ⟶ GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) [Mono ρ.hom.hom]
    (diag : e ≫ ρ = CommGroupScheme.groupHom f ≫ GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
    {α : characterLattice A} (hα : α ∈ relativeRoots e) :
    ∃ i j, α = matrixWeight f i - matrixWeight f j := by
  let : Smooth (GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
    GeneralLinear.smoothStatement (Fin n) _
  have h := roots_subset_comp ρ e hα
  rw [diag] at h
  obtain ⟨_, χ, hχ, rfl⟩ := (mem_roots_comp_iff (isSplitTorus_splitTorus _) split f _ α).mp h
  rw [GeneralLinear.roots_diagonalTorus] at hχ
  obtain ⟨i, j, _, hij⟩ := hχ
  have hχ' := congrArg (splitTorus.characterLatticeEquiv F (ULift.{u} (Fin n))).symm hij
  rw [AddEquiv.symm_apply_apply, map_sub] at hχ'
  refine ⟨i, j, ?_⟩
  rw [hχ', Preadditive.comp_sub]
  rfl

/-- The two changes of flag used in the vertical composite. Each pair of
orders is written before transporting the second flag by the chosen lift. -/
def FlagChange (b : Fin n → ℝ) (a : Fin n → ℤ) (s t : Fin n → ℤ) : Prop :=
  (s = sorted b a ∧ t = middle b a ∧ ∀ i, -1 ≤ a i ∧ a i ≤ 1) ∨
    (s = middle b a ∧ t = bottom b a)

theorem FlagChange.gap {b : Fin n → ℝ} {a s t : Fin n → ℤ} (change : FlagChange b a s t)
    (i j : Fin n) (hs : s i < s j) (ht : t j < t i) : b j < b i := by
  rcases change with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl⟩
  · exact ((reorder_inversion b a ha i j).mp ⟨hs, ht⟩).1
  · exact ((long_inversion b a i j).mp ⟨hs, ht⟩).1

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M P P' Q U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [Smooth G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {p' : P' ⟶ G} {l' : M ⟶ P'}
  {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) (r' : ParabolicRootPresentation p' l' a)
  (hM : l ≫ p = l' ≫ p')
  {u₀ : U ⟶ P} (hu : LeviSubgroup.IsGeometricUnipotentRadical u₀)
  {q : Q ⟶ G}
  (hQ : (Dynamic.parabolic
    (CommGroupScheme.groupHom (-r'.splitComponentCocharacter) ≫ a ≫ l' ≫ p')).IsRepresentedBy q)
  {v₀ : V ⟶ Q} (hv : LeviSubgroup.IsGeometricUnipotentRadical v₀)

/-- Read one coordinate of the real parameter from the norm of the
character at a uniformizer. The factor `m` can record the size of the
block in a determinant twist. The duality is tested on integral characters. -/
theorem coordinate_realPart (split : IsSplitTorus A.toGrp)
    (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A))
    (χ : rationalPoints A.toGrp →* ℂˣ)
    (ω : characterLattice A) (y : cocharacterLattice A) {m b : ℝ} (hm : m ≠ 0)
    (dual : ∀ ξ : characterLattice A,
      m * B ((1 : ℝ) ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] ω) = (latticePairing A ξ y : ℝ))
    (norm : ‖(χ (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd y)) : ℂ)‖ =
      (LocalField.residueCardinality F : ℝ) ^ (-(m * b))) :
    B (SplitTorus.normalizedRealPart split χ) ((1 : ℝ) ⊗ₜ[ℤ] ω) = b := by
  have he : m • B.flip ((1 : ℝ) ⊗ₜ[ℤ] ω) =
      (RealTorusSpace.pair A).flip ((1 : ℝ) ⊗ₜ[ℤ] y) := by
    apply AlgebraTensorModule.ext
    intro t ξ
    change m * B (t ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] ω) =
      RealTorusSpace.pair A (t ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] y)
    rw [RealTorusSpace.pair_tmul_tmul, mul_one, ← dual ξ]
    have ht : t ⊗ₜ[ℤ] ξ = t • ((1 : ℝ) ⊗ₜ[ℤ] ξ) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm]
  apply mul_left_cancel₀ hm
  have hh := LinearMap.congr_fun he (SplitTorus.normalizedRealPart split χ)
  change m * B _ _ = RealTorusSpace.pair A _ _ at hh
  rw [hh, SplitTorus.pair_normalizedRealPart_tmul, one_mul]
  exact normLog_eq_of_rpow (by exact_mod_cast LocalField.residueCardinality_gt_one F)
    _ (m * b) norm.symm

local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

include hM hu hQ hv

/-- A single scale for all weights is allowed, as is adding the same central
constant to their pairings with the real part of the unramified twist. -/
theorem strict_region
    (ρ : G ⟶ GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) [Mono ρ.hom.hom]
    (diag : (a ≫ l ≫ p) ≫ ρ = CommGroupScheme.groupHom f ≫
      GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
    (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A))
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r))
    (b : Fin n → ℝ) (wing s t : Fin n → ℤ) (change : FlagChange b wing s t)
    (first : ∀ i, latticePairing A (matrixWeight f i) r.splitComponentCocharacter = -s i)
    (second : ∀ i, latticePairing A (matrixWeight f i) r'.splitComponentCocharacter = -t i)
    {c d : ℝ} (pos : 0 < c)
    (realPart : ∀ i, B (SplitTorus.normalizedRealPart
      r.isCompatible.splitComponent.1.isSplitSubtorus.1
      (χ.val.toMonoidHom.comp (parabolicSplitComponentPointHom r)))
        ((1 : ℝ) ⊗ₜ[ℤ] matrixWeight f i) = c * b i + d) :
    χ ∈ parabolicPointUnramifiedIntertwiningRegion r B u₀ q v₀ 0 := by
  apply (mem_parabolicPointUnramifiedIntertwiningRegion r r' hM hu hQ hv B 0 χ).mpr
  intro α hα h₁ h₂
  obtain ⟨i, j, rfl⟩ := exists_weight_difference f _
    r.isCompatible.splitComponent.1.isSplitSubtorus.1 ρ diag hα
  rw [map_sub, LinearMap.sub_apply, first, first] at h₁
  rw [map_sub, LinearMap.sub_apply, second, second] at h₂
  rw [tmul_sub, map_sub, realPart, realPart, sub_pos]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (change.gap i j (by omega) (by omega)) pos) _

/-- In diagonal coordinates the cocharacters give the two orders and
the uniformizer norms give the exponents, with one size per coordinate. -/
theorem strict_region_of_norms
    (ρ : G ⟶ GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) [Mono ρ.hom.hom]
    (diag : (a ≫ l ≫ p) ≫ ρ = CommGroupScheme.groupHom f ≫
      GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
    (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar A))
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r))
    (b : Fin n → ℝ) (wing s t : Fin n → ℤ) (change : FlagChange b wing s t)
    (first : ∀ i, splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin n))
      (r.splitComponentCocharacter ≫ f) (ULift.up i) = -s i)
    (second : ∀ i, splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin n))
      (r'.splitComponentCocharacter ≫ f) (ULift.up i) = -t i)
    (y : Fin n → cocharacterLattice A) (m : Fin n → ℝ) (hm : ∀ i, m i ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (dual : ∀ i, ∀ ξ : characterLattice A,
      m i * B ((1 : ℝ) ⊗ₜ[ℤ] ξ) ((1 : ℝ) ⊗ₜ[ℤ] matrixWeight f i) =
        c * (latticePairing A ξ (y i) : ℝ))
    (norm : ∀ i, ‖(χ.val (parabolicSplitComponentPointHom r
      (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd (y i)))) : ℂ)‖ =
        (LocalField.residueCardinality F : ℝ) ^ (-(m i * b i))) :
    χ ∈ parabolicPointUnramifiedIntertwiningRegion r B u₀ q v₀ 0 := by
  apply strict_region f r r' hM hu hQ hv ρ diag B χ b wing s t change
    (fun i => (matrixWeight_pair f _ i).trans (first i))
    (fun i => (matrixWeight_pair f _ i).trans (second i))
    (c := c) (d := 0) hc
  intro i
  rw [add_zero]
  refine coordinate_realPart _ B _ (matrixWeight f i) (y i) (div_ne_zero (hm i) hc.ne') ?_ ?_
  · intro ξ
    rw [div_mul_eq_mul_div, dual i, mul_div_cancel_left₀ _ hc.ne']
  · rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    exact norm i

/-- The form is the one induced by the relative Weyl group on the
maximal split torus of the root presentation. -/
theorem strict_weyl_region
    [Mono r.data.i.hom.hom.left] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    [Fintype (relativeWeylGroup r.data.i)]
    (ρ : G ⟶ GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) [Mono ρ.hom.hom]
    (diag : (a ≫ l ≫ p) ≫ ρ = CommGroupScheme.groupHom f ≫
      GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F))
    (χ : unramifiedCharacters (parabolicLeviRationalNormCharacters r))
    (b : Fin n → ℝ) (wing s t : Fin n → ℤ) (change : FlagChange b wing s t)
    (first : ∀ i, splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin n))
      (r.splitComponentCocharacter ≫ f) (ULift.up i) = -s i)
    (second : ∀ i, splitTorus.cocharacterLatticeEquiv F (ULift.{u} (Fin n))
      (r'.splitComponentCocharacter ≫ f) (ULift.up i) = -t i)
    (y : Fin n → cocharacterLattice A) (m : Fin n → ℝ) (hm : ∀ i, m i ≠ 0)
    {I : Type*} [Fintype I] (D : BlockBasis r.data.i r.data.f (matrixWeight f) y m I)
    (norm : ∀ i, ‖(χ.val (parabolicSplitComponentPointHom r
      (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd (y i)))) : ℂ)‖ =
        (LocalField.residueCardinality F : ℝ) ^ (-(m i * b i))) :
    χ ∈ parabolicPointUnramifiedIntertwiningRegion r
      (weylInducedCharacterForm r.isCompatible.splitComponent.1.isSplitSubtorus.1
        r.isCompatible.maximalSplit.isSplitSubtorus.1 r.data.f r.data.i) u₀ q v₀ 0 := by
  obtain ⟨c, hc, dual⟩ := D.dual r.isCompatible.splitComponent.1.isSplitSubtorus.1
    r.isCompatible.maximalSplit.isSplitSubtorus.1
  exact strict_region_of_norms f r r' hM hu hQ hv ρ diag _ χ b wing s t change first second
    y m hm hc dual norm

end Langlands.Endoscopy.CoTempered.MainDiagram.BlockOrders
