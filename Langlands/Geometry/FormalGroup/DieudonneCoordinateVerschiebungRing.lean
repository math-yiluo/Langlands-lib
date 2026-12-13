import Langlands.Geometry.FormalGroup.DieudonneCoordinateVerschiebung

/-! # Multiplicativity of coordinate Verschiebung -/

noncomputable section

open scoped TensorProduct

namespace Langlands.DieudonneCovectors

open WithConv GroupScheme.Cartier.FiniteDual

universe u v

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
variable (A : Type v) [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

local notation "V" => coordinateVerschiebung p k A
local notation "σ" => frobeniusEquiv k p

private local instance dualTensorCharP : CharP (Dual k A ⊗[k] Dual k A) p :=
  bialgebraCharP p k (Dual k A ⊗[k] Dual k A)

private theorem tensorVerschiebung_pairing (a b : A) (t : Dual k A ⊗[k] Dual k A) :
    (σ).symm (tensorDual (t ^ p) (a ⊗ₜ[k] b)) = tensorDual t (V a ⊗ₜ[k] V b) := by
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    rw [Algebra.TensorProduct.tmul_pow, tensorDual_tmul, tensorDual_tmul, map_mul,
      coordinateVerschiebung_pairing, coordinateVerschiebung_pairing]
  | add s t hs ht =>
    rw [add_pow_char s t p]
    simp only [map_add, LinearMap.add_apply, hs, ht]

theorem coordinateVerschiebung_mul (a b : A) : V (a * b) = V a * V b := by
  apply (Module.evalEquiv k A).injective
  apply LinearMap.ext
  intro ξ
  change toConv ξ (V (a * b)) = toConv ξ (V a * V b)
  rw [coordinateVerschiebung_pairing, ← tensorDual_comul, ← tensorDual_comul]
  change (σ).symm (tensorDual (Bialgebra.comulAlgHom k (Dual k A) (toConv ξ ^ p)) (a ⊗ₜ[k] b)) =
    tensorDual (Bialgebra.comulAlgHom k (Dual k A) (toConv ξ)) (V a ⊗ₜ[k] V b)
  rw [map_pow, tensorVerschiebung_pairing]

@[simp]
theorem coordinateVerschiebung_one : V 1 = 1 := by
  apply (Module.evalEquiv k A).injective
  apply LinearMap.ext
  intro ξ
  change toConv ξ (V 1) = toConv ξ 1
  rw [coordinateVerschiebung_pairing]
  change (σ).symm (Bialgebra.counitAlgHom k (Dual k A) (toConv ξ ^ p)) =
    Bialgebra.counitAlgHom k (Dual k A) (toConv ξ)
  rw [map_pow]
  exact (σ).symm_apply_apply _

/-- Coordinate Verschiebung is a ring endomorphism and acts on scalars by
the inverse Frobenius of the base. -/
def coordinateVerschiebungRingHom : A →+* A where
  toFun := V
  map_one' := coordinateVerschiebung_one p k A
  map_mul' := coordinateVerschiebung_mul p k A
  map_zero' := map_zero V
  map_add' := map_add V

@[simp]
theorem coordinateVerschiebungRingHom_apply (a : A) :
    coordinateVerschiebungRingHom p k A a = V a := rfl

/-- Coordinate Verschiebung preserves every power of the nilradical. -/
theorem coordinateVerschiebung_mem_nilradical_pow {n : ℕ} {a : A}
    (ha : a ∈ nilradical A ^ n) : V a ∈ nilradical A ^ n := by
  let f := coordinateVerschiebungRingHom p k A
  have hf : Ideal.map f (nilradical A) ≤ nilradical A := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    exact mem_nilradical.mpr ((mem_nilradical.mp hb).map f)
  have he : f a ∈ Ideal.map f (nilradical A ^ n) := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at he
  exact pow_le_pow_left' hf n he

end Langlands.DieudonneCovectors
