import Langlands.Representation.Archimedean.CoverOppositePeakAlgebra

/-!
# Compression of left multiplication to the opposite contraction

Projecting along the convergent subalgebra gives an ambient matrix
coefficient of the compact coordinate on the opposite cell.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "C" => contractionSpace P.regularUnit⁻¹
local notation "B" => convergentConjugationSubalgebra P.regularUnit

/-- Projection to the opposite contraction space along the convergent subalgebra. -/
def oppositeContractionProjection : 𝔸 →ₗ[ℝ] C :=
  (C).projectionOnto (B).toSubmodule P.isCompl_oppositeContraction_convergentConjugation

theorem oppositeContractionProjection_eq_zero_iff {x : 𝔸} :
    P.oppositeContractionProjection x = 0 ↔ x ∈ B :=
  Submodule.projectionOnto_apply_eq_zero_iff P.isCompl_oppositeContraction_convergentConjugation

@[simp] theorem oppositeContractionProjection_apply_coe (x : C) :
    P.oppositeContractionProjection (x : 𝔸) = x :=
  Submodule.projectionOnto_apply_left P.isCompl_oppositeContraction_convergentConjugation x

theorem sub_oppositeContractionProjection_mem (x : 𝔸) :
    x - (P.oppositeContractionProjection x : 𝔸) ∈ B :=
  Submodule.sub_projection_mem P.isCompl_oppositeContraction_convergentConjugation x

/-- Left multiplication followed by projection to the opposite contracting space. -/
def oppositeCompression : 𝔸 →ₗ[ℝ] Module.End ℝ C where
  toFun x := P.oppositeContractionProjection ∘ₗ LinearMap.mulLeft ℝ x ∘ₗ (C).subtype
  map_add' x y := by
    ext z
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
      LinearMap.add_apply, add_mul, map_add, Submodule.coe_add]
  map_smul' r x := by
    ext z
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.mulLeft_apply,
      RingHom.id_apply, LinearMap.smul_apply, smul_mul_assoc, map_smul, Submodule.coe_smul]

theorem oppositeCompression_apply (x : 𝔸) (z : C) :
    P.oppositeCompression x z = P.oppositeContractionProjection (x * (z : 𝔸)) :=
  rfl

@[simp] theorem oppositeCompression_one : P.oppositeCompression 1 = 1 := by
  ext z
  simp [oppositeCompression_apply]

theorem oppositeCompression_projection_mul {x : 𝔸} (hx : x ∈ B) (y : 𝔸) :
    P.oppositeCompression x (P.oppositeContractionProjection y) =
      P.oppositeContractionProjection (x * y) := by
  have h := (B).mul_mem hx (P.sub_oppositeContractionProjection_mem y)
  rw [← P.oppositeContractionProjection_eq_zero_iff, mul_sub, map_sub, sub_eq_zero] at h
  exact h.symm

theorem oppositeCompression_mul_of_mem_convergent {x y : 𝔸} (hx : x ∈ B) :
    P.oppositeCompression (x * y) = P.oppositeCompression x * P.oppositeCompression y := by
  apply LinearMap.ext
  intro z
  rw [P.oppositeCompression_apply (x * y), mul_assoc, Module.End.mul_apply,
    P.oppositeCompression_apply y, P.oppositeCompression_projection_mul hx]

theorem det_oppositeCompression_ne_zero_of_mem_convergent {u : 𝔸ˣ}
    (hu : (u : 𝔸) ∈ B) : (P.oppositeCompression (u : 𝔸)).det ≠ 0 := by
  have hEq : P.oppositeCompression (u : 𝔸) *
      P.oppositeCompression ((u⁻¹ : 𝔸ˣ) : 𝔸) = 1 := by
    rw [← P.oppositeCompression_mul_of_mem_convergent hu, Units.mul_inv,
      P.oppositeCompression_one]
  intro hz
  have h := congrArg (fun f : Module.End ℝ C => f.det) hEq
  change LinearMap.det (_ * _) = LinearMap.det (1 : Module.End ℝ C) at h
  rw [map_mul, hz, zero_mul, map_one] at h
  exact zero_ne_one h

theorem coe_mem_convergentConjugationSubalgebra_of_parabolic {u : 𝔸ˣ}
    (hu : u ∈ P.parabolicUnits) : (u : 𝔸) ∈ B := by
  obtain ⟨z, hz, n, hn, rfl⟩ := P.mem_parabolicUnits_iff.mp hu
  have hnc : (n : 𝔸) - 1 ∈ B :=
    contractionSpace_le_convergentConjugationSubalgebra P.regularUnit
      (P.mem_contractUnits_iff_sub_one.mp hn).2
  have hnB : (n : 𝔸) ∈ B := by
    simpa only [sub_add_cancel] using (B).add_mem hnc (B).one_mem
  exact (B).mul_mem (mem_convergentConjugationSubalgebra_of_commute
    (P.commute_regularUnit_val hz)) hnB

theorem sub_one_mem_oppositeContractionSpace {u : 𝔸ˣ}
    (hu : u ∈ P.oppositePair.contractUnits) : (u : 𝔸) - 1 ∈ C := by
  rw [← P.regularUnit_oppositePair]
  exact (P.oppositePair.mem_contractUnits_iff_sub_one.mp hu).2

theorem mul_mem_oppositeContractionSpace_of_oppositeContractUnits {u : 𝔸ˣ}
    (hu : u ∈ P.oppositePair.contractUnits) {x : 𝔸} (hx : x ∈ C) :
    (u : 𝔸) * x ∈ C := by
  simpa only [sub_mul, one_mul, sub_add_cancel] using
    (C).add_mem (contractionSpace_mul_mem (P.sub_one_mem_oppositeContractionSpace hu) hx) hx

theorem det_oppositeCompression_ne_zero_of_mem_oppositeContractUnits {u : 𝔸ˣ}
    (hu : u ∈ P.oppositePair.contractUnits) : (P.oppositeCompression (u : 𝔸)).det ≠ 0 := by
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  intro x y he
  have h (z : C) : P.oppositeCompression (u : 𝔸) z =
      ⟨(u : 𝔸) * (z : 𝔸), P.mul_mem_oppositeContractionSpace_of_oppositeContractUnits hu z.2⟩ :=
    Submodule.projectionOnto_apply_of_mem_left P.isCompl_oppositeContraction_convergentConjugation _
  rw [h x, h y] at he
  exact Subtype.ext (u.isUnit.mul_left_cancel (congrArg Subtype.val he))

/-- The compressed inverse of an element in the opposite cell has nonzero determinant. -/
theorem det_oppositeCompression_inv_ne_zero_of_factorization {k b n : 𝔸ˣ}
    (h : k * b = n) (hb : b ∈ P.parabolicUnits) (hn : n ∈ P.oppositePair.contractUnits) :
    (P.oppositeCompression ((k⁻¹ : 𝔸ˣ) : 𝔸)).det ≠ 0 := by
  have he : k⁻¹ = b * n⁻¹ := by rw [← h, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hb' := P.coe_mem_convergentConjugationSubalgebra_of_parabolic hb
  rw [he, Units.val_mul, P.oppositeCompression_mul_of_mem_convergent hb', map_mul]
  exact mul_ne_zero (P.det_oppositeCompression_ne_zero_of_mem_convergent hb')
    (P.det_oppositeCompression_ne_zero_of_mem_oppositeContractUnits
      (P.oppositePair.contractUnits.inv_mem hn))

/-- The opposite displacement satisfies a linear equation with the compressed inverse. -/
theorem oppositeCompression_displacement {k b n : 𝔸ˣ} (h : k * b = n)
    (hb : b ∈ P.parabolicUnits) (hn : n ∈ P.oppositePair.contractUnits) :
    P.oppositeCompression ((k⁻¹ : 𝔸ˣ) : 𝔸)
      ⟨(n : 𝔸) - 1, P.sub_one_mem_oppositeContractionSpace hn⟩ =
        -P.oppositeContractionProjection ((k⁻¹ : 𝔸ˣ) : 𝔸) := by
  have he : (↑k⁻¹ : 𝔸) * (n : 𝔸) = b := by rw [← h, Units.val_mul, ← mul_assoc,
    Units.inv_mul, one_mul]
  rw [P.oppositeCompression_apply, mul_sub, mul_one, he, map_sub,
    P.oppositeContractionProjection_eq_zero_iff.mpr
      (P.coe_mem_convergentConjugationSubalgebra_of_parabolic hb), zero_sub]

/-- Invertibility of the compression gives a factorization in the ambient
unit group with an opposite displacement and a convergent factor. -/
theorem exists_convergent_factor_of_det_oppositeCompression_inv_ne_zero (k : 𝔸ˣ)
    (hk : (P.oppositeCompression ((k⁻¹ : 𝔸ˣ) : 𝔸)).det ≠ 0) :
    ∃ (n b : 𝔸ˣ), k = n * b ∧ (n : 𝔸) - 1 ∈ C ∧ (b : 𝔸) ∈ B := by
  let T := P.oppositeCompression ((k⁻¹ : 𝔸ˣ) : 𝔸)
  have hi : Function.Injective T := by
    rwa [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot] at hk
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi
    (-P.oppositeContractionProjection ((k⁻¹ : 𝔸ˣ) : 𝔸))
  obtain ⟨n, hn⟩ := isUnit_one_add_of_mem_contractionSpace x.2
  have hnC : (n : 𝔸) - 1 ∈ C := by simpa only [hn, add_sub_cancel_left] using x.2
  have hb : ((k⁻¹ * n : 𝔸ˣ) : 𝔸) ∈ B := by
    apply P.oppositeContractionProjection_eq_zero_iff.mp
    change P.oppositeContractionProjection
      (↑k⁻¹ * (n : 𝔸)) = 0
    rw [hn, mul_add, mul_one, map_add, ← P.oppositeCompression_apply (z := x)]
    change P.oppositeContractionProjection _ + T x = 0
    rw [hx, add_neg_cancel]
  exact ⟨n, (k⁻¹ * n)⁻¹, by simp, hnC, unit_inv_mem_convergentConjugationSubalgebra hb⟩

end Langlands.RealReductive.ParabolicPair
