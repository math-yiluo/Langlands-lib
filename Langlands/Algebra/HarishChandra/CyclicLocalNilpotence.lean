import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Mathlib.Algebra.Lie.Sl2

/-! # Local nilpotence on a cyclic Lie module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra SpecialLinearWeights

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- Vectors killed by some power of an endomorphism. -/
def locallyNilpotentSubmodule (T : Module.End ℂ V) : Submodule ℂ V :=
  T.maxGenEigenspace 0

theorem mem_locallyNilpotentSubmodule (T : Module.End ℂ V) (w : V) :
    w ∈ locallyNilpotentSubmodule T ↔ ∃ n : ℕ, (T ^ n) w = 0 := by
  simp [locallyNilpotentSubmodule]

/-- An invariant submodule containing a vector contains its enveloping orbit. -/
theorem cyclicLieSubmodule_le_of_stable (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Submodule ℂ V)
    (hS : ∀ Y : L, S ≤ S.comap (d Y)) {w : V} (hw : w ∈ S) :
    cyclicLieSubmodule d w ≤ S := by
  rintro _ ⟨z, rfl⟩
  change UniversalEnvelopingAlgebra.lift ℂ d z w ∈ S
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℂ L t = z :=
    RingCon.mkₐ_surjective (α := ℂ) _ z
  induction t using TensorAlgebra.induction generalizing w with
  | algebraMap a =>
    simpa only [AlgHom.commutes, Module.algebraMap_end_apply] using S.smul_mem a hw
  | «ι» Y =>
    change UniversalEnvelopingAlgebra.lift ℂ d (UniversalEnvelopingAlgebra.ι ℂ Y) w ∈ S
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hS Y hw
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact S.add_mem (ha hw) (hb hw)
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact ha (hb hw)

private theorem pow_lie_apply_eq_zero (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X : L)
    (a b : ℕ) {Y : L} {w : V}
    (hY : (ad ℂ L X ^ a) Y = 0) (hw : (d X ^ b) w = 0) :
    (d X ^ (a + b)) (d Y w) = 0 := by
  induction a generalizing b Y w with
  | zero =>
    have h : Y = 0 := by simpa using hY
    simp [h]
  | succ a iha =>
    induction b generalizing w with
    | zero =>
      have h : w = 0 := by simpa using hw
      simp [h]
    | succ b ihb =>
      have hY' : (ad ℂ L X ^ a) ⁅X, Y⁆ = 0 := by
        simpa only [pow_succ, Module.End.mul_apply, LieAlgebra.ad_apply] using hY
      have hw' : (d X ^ b) (d X w) = 0 := by
        simpa only [pow_succ, Module.End.mul_apply] using hw
      have hcomm : d X (d Y w) = d ⁅X, Y⁆ w + d Y (d X w) := by
        have h := LinearMap.congr_fun (map_lie_eq d X Y) w
        rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h
        exact sub_eq_iff_eq_add.mp h
      have hleft : (d X ^ (a.succ + b)) (d ⁅X, Y⁆ w) = 0 := by
        simpa only [Nat.succ_add, Nat.add_succ] using iha b.succ hY' hw
      rw [Nat.add_succ, pow_succ, Module.End.mul_apply, hcomm, map_add, hleft, ihb hw', add_zero]

/-- If the adjoint of `X` is nilpotent, the vectors on which `X` acts locally
nilpotently form a Lie-invariant subspace. -/
theorem locallyNilpotentSubmodule_lie_stable (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X : L)
    (hX : IsNilpotent (ad ℂ L X)) (Y : L) :
    locallyNilpotentSubmodule (d X) ≤ (locallyNilpotentSubmodule (d X)).comap (d Y) := by
  intro w hw
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := (mem_locallyNilpotentSubmodule (d X) w).mp hw
  have hY : (ad ℂ L X ^ a) Y = 0 := by rw [ha, LinearMap.zero_apply]
  exact (mem_locallyNilpotentSubmodule (d X) _).mpr ⟨a + b, pow_lie_apply_eq_zero d X a b hY hb⟩

/-- Local nilpotence on a cyclic generator extends to the entire cyclic
module when the adjoint action of the same Lie element is nilpotent. -/
theorem cyclicLieSubmodule_le_locallyNilpotentSubmodule (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : L) (hX : IsNilpotent (ad ℂ L X)) {w : V} (hw : ∃ n : ℕ, (d X ^ n) w = 0) :
    cyclicLieSubmodule d w ≤ locallyNilpotentSubmodule (d X) :=
  cyclicLieSubmodule_le_of_stable d _ (locallyNilpotentSubmodule_lie_stable d X hX)
    ((mem_locallyNilpotentSubmodule _ _).mpr hw)

open LieModule in
/-- The weight of an `sl₂` primitive vector is a natural number if a power
of the lowering operator kills that vector. -/
theorem sl2PrimitiveWeight_exists_nat_of_lowering_pow_eq_zero
    [LieRingModule L V] [LieModule ℂ L V] {H E F : L} {t : IsSl2Triple H E F}
    {w : V} {c : ℂ} (p : t.HasPrimitiveVectorWith w c)
    (hw : ∃ n : ℕ, (toEnd ℂ L V F ^ n) w = 0) :
    ∃ n : ℕ, c = n := by
  obtain ⟨n, hn, hnnext⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (toEnd ℂ L V F ^ n) w = 0) (by simpa using p.ne_zero) hw
  have h := p.lie_e_pow_succ_toEnd_f n
  rw [hnnext, lie_zero, eq_comm, smul_eq_zero_iff_left hn, mul_eq_zero, sub_eq_zero] at h
  exact ⟨n, h.resolve_left (Nat.cast_add_one_ne_zero n)⟩

end Langlands.Archimedean
