import Langlands.Endoscopy.Weighted.ScalarLattice
import Langlands.GroupScheme.Reductive.AffinePinnedScalingDifferential

/-! # Comparing geometric Lie lattices along identified separable closures -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : IntegralModel ↥𝒪[F] F G)

local notation "E" => SeparableClosure F
local notation "vE" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

private theorem integral_coefficient (a : ↥𝒪[F]) : 0 ≤ vE (algebraMap F E (a : F)) := by
  by_cases h : (a : F) = 0
  · simp [h]
  let u := Units.mk0 (a : F) h
  have hu : 0 ≤ FML.ord F (u : F) := (FML.ord_nonneg_iff_mem_integer F _).mpr a.property
  rw [Plancherel.fieldOrderUnits_ord, WithTop.coe_nonneg] at hu
  change 0 ≤ vE (algebraMap F E (u : F))
  rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_nonneg]
  exact_mod_cast hu

section Image
variable {L : Type u} [Field L] [Algebra F L] (j : SeparableClosure F →ₐ[F] L)

/-- The geometric lattice in a common coefficient field. -/
def transportedLattice : Set (Additive (lieKernel G L)) :=
  lieKernelMapLinear G j '' geometricLattice B

private theorem rational_mem {x : RationalLie.Space G} (hx : x ∈ RationalLie.lattice B) :
    lieKernelMapLinear G (Algebra.ofId F L) x ∈ transportedLattice B j := by
  refine ⟨lieKernelMapLinear G (Algebra.ofId F E) x, ?_, Lie.lieKernelMapLinear_base G j x⟩
  refine ⟨1, fun _ => x, fun _ => 1, fun _ => hx, fun _ => by simp, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  rfl

variable [LocallyOfFiniteType G.X.hom] (hB : B.IsSmooth)
include hB

private theorem add_mem {x y : Additive (lieKernel G L)}
    (hx : x ∈ transportedLattice B j) (hy : y ∈ transportedLattice B j) :
    x + y ∈ transportedLattice B j := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨a + b, ?_, map_add _ _ _⟩
  obtain ⟨n, e, _, he⟩ := integralCoordinates B hB
  apply (he _).mpr
  intro i
  rw [map_add, Pi.add_apply]
  exact le_trans (le_min ((he a).mp ha i) ((he b).mp hb i)) (AddValuation.map_add _ _ _)

private theorem sum_mem {n : ℕ} (x : Fin n → Additive (lieKernel G L))
    (hx : ∀ i, x i ∈ transportedLattice B j) : (∑ i, x i) ∈ transportedLattice B j := by
  change ∀ i, ∃ y ∈ geometricLattice B, lieKernelMapLinear G j y = x i at hx
  choose y hy hxy using hx
  refine ⟨∑ i, y i, ?_, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => hxy i⟩
  obtain ⟨m, e, _, he⟩ := integralCoordinates B hB
  apply (he _).mpr
  intro k
  rw [map_sum, Finset.sum_apply]
  exact AddValuation.map_le_sum _ fun i _ => (he _).mp (hy i) k

private theorem smul_mem (a : E) (ha : 0 ≤ vE a) {x : Additive (lieKernel G L)}
    (hx : x ∈ transportedLattice B j) : j a • x ∈ transportedLattice B j := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨a • y, ?_, map_smulₛₗ _ _ _⟩
  obtain ⟨n, e, _, he⟩ := integralCoordinates B hB
  apply (he _).mpr
  intro i
  rw [map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
  exact add_nonneg ha ((he _).mp hy i)

end Image

section Compare
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra F K] [Algebra F (SeparableClosure K)]
  [IsScalarTower F K (SeparableClosure K)]
  [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
  [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
  (j : SeparableClosure F →ₐ[F] SeparableClosure K) (hj : Function.Surjective j)
  (hv : ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation K (SeparableClosure K) (j x) ↔
    0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) x)

local notation "L" => SeparableClosure K
local notation "GK" => CategoryTheory.Functor.obj (GroupScheme.baseChange (Spec.algebraMap F K)) G
local notation "vL" => LocalField.algebraicExtensionAddValuation K (SeparableClosure K)
local notation "κ" => Lie.kernelBaseChangeLinearEquiv F K G (SeparableClosure K)

include hv in
private theorem forward {x : Additive (lieKernel G E)} (hx : x ∈ geometricLattice B)
    {y : Additive (lieKernel (GK) L)} (hxy : (κ) y = lieKernelMapLinear G j x) :
    y ∈ geometricLattice (B.baseChange ↥𝒪[K] K) := by
  obtain ⟨n, z, a, hz, ha, rfl⟩ := hx
  refine ⟨n, fun i => rationalExtension K G (z i), fun i => j (a i),
    fun i => rationalExtension_mem B K (hz i), fun i => (hv _).mpr (ha i), ?_⟩
  apply (κ).injective
  rw [hxy, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smulₛₗ]
  exact congrArg (j (a i) • ·) ((rationalExtension_coefficients K L (z i)).trans
    (Lie.lieKernelMapLinear_base G j (z i)).symm)

variable [LocallyOfFiniteType G.X.hom] (hB : B.IsSmooth)
include hB hj hv

omit [Algebra F K] [IsScalarTower F K (SeparableClosure K)] [Algebra ↥𝒪[F] ↥𝒪[K]]
  [Algebra ↥𝒪[F] K] [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K] in
private theorem scale_image (a : L) (ha : 0 ≤ vL a) {x : Additive (lieKernel G L)}
    (hx : x ∈ transportedLattice B j) : a • x ∈ transportedLattice B j := by
  obtain ⟨b, rfl⟩ := hj a
  exact smul_mem B j hB b ((hv b).mp ha) hx

private theorem generator (y : RationalLie.Space (GK))
    (hy : y ∈ RationalLie.lattice (B.baseChange ↥𝒪[K] K)) :
    (κ) (lieKernelMapLinear (GK) (Algebra.ofId K L) y) ∈ transportedLattice B j := by
  refine induction_baseChange B K hB (fun z =>
    (κ) (lieKernelMapLinear (GK) (Algebra.ofId K L) z) ∈ transportedLattice B j) ?_ ?_ y hy
  · intro z w hz hw
    rw [map_add, map_add]
    exact add_mem B j hB hz hw
  · intro a x hx
    rw [map_smulₛₗ, map_smul, rationalExtension_coefficients]
    exact scale_image B j hj hv hB _ (integral_coefficient a) (rational_mem B j hx)

private theorem reverse {y : Additive (lieKernel (GK) L)}
    (hy : y ∈ geometricLattice (B.baseChange ↥𝒪[K] K)) : (κ) y ∈ transportedLattice B j := by
  obtain ⟨n, z, a, hz, ha, rfl⟩ := hy
  rw [map_sum]
  apply sum_mem B j hB
  intro i
  rw [map_smul]
  exact scale_image B j hj hv hB (a i) (ha i) (generator B j hj hv hB (z i) (hz i))

/-- A comparison of tangent points identifies membership in the geometric
lattices over the two separable closures. -/
theorem geometric_iff {x : Additive (lieKernel G E)} {y : Additive (lieKernel (GK) L)}
    (hxy : (κ) y = lieKernelMapLinear G j x) :
    y ∈ geometricLattice (B.baseChange ↥𝒪[K] K) ↔ x ∈ geometricLattice B := by
  refine ⟨fun hy => ?_, fun hx => forward B j hv hx hxy⟩
  obtain ⟨z, hz, he⟩ := reverse B j hj hv hB hy
  have e := Lie.lieKernelMapLinear_injective_of_injective G j j.injective (he.trans hxy)
  exact e ▸ hz

/-- A primitive generator stays primitive. -/
theorem primitive_baseChange {x : Additive (lieKernel G E)} {y : Additive (lieKernel (GK) L)}
    (hxy : (κ) y = lieKernelMapLinear G j x) (hx : Primitive B x) :
    Primitive (B.baseChange ↥𝒪[K] K) y := by
  intro a
  obtain ⟨b, rfl⟩ := hj a
  have he : (κ) (j b • y) = lieKernelMapLinear G j (b • x) := by
    rw [map_smul, hxy, map_smulₛₗ]
    rfl
  exact (geometric_iff B j hj hv hB he).trans ((hx b).trans (hv b).symm)

end Compare

end Langlands.Endoscopy.Weighted.LocalModel
