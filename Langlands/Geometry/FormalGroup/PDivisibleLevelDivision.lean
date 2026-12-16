import Langlands.Geometry.FormalGroup.PDivisibleLevelDivisionStatement
import Langlands.Geometry.FormalGroup.DieudonneTowerHom
import Langlands.Geometry.FormalGroup.FiniteDieudonneProof

/-! # Dividing integral tower morphisms using Dieudonné modules -/

open CategoryTheory

universe u

namespace Langlands.PDivisibleGroup

/-- Pointwise divisibility of a Dieudonné morphism gives divisibility in Hom.
Using natural multiples makes cancellation compatible with both semilinear maps. -/
private theorem divideIntertwiner {p : ℕ} [Fact p.Prime] {k : Type u}
    [Field k] [CharP k p] [PerfectRing k p] {M N : DieudonneModule p k}
    (t : M.Hom N) (n : ℕ)
    (h : ∀ x, ∃ y : N.X, (p : WittVector p k) ^ n • y = t.val x) :
    ∃ s : M.Hom N, p ^ n • s = t := by
  have cancel {x y : N.X} (hxy : p ^ n • x = p ^ n • y) : x = y := by
    apply smul_right_injective N.X (pow_ne_zero n (WittVector.p_nonzero p k))
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hxy
  choose q hq using h
  have hmul (x : M.X) : p ^ n • q x = t.val x := by
    rw [← Nat.cast_smul_eq_nsmul (WittVector p k), Nat.cast_pow, hq]
  let s : M.X →ₗ[WittVector p k] N.X := {
    toFun := q
    map_add' := fun x y => cancel (by rw [smul_add, hmul, hmul, hmul, map_add])
    map_smul' := fun a x => cancel (by
      rw [RingHom.id_apply, smul_comm (p ^ n) a, hmul, hmul, map_smul]) }
  have hs : M.Intertwines N s := by
    constructor
    · intro x
      change q (M.F x) = N.F (q x)
      apply cancel
      rw [← map_nsmul N.F, hmul, hmul, t.property.1]
    · intro x
      change q (M.V x) = N.V (q x)
      apply cancel
      rw [← map_nsmul N.V, hmul, hmul, t.property.2]
  exact ⟨⟨s, hs⟩, Subtype.ext (LinearMap.ext hmul)⟩

/-- A morphism vanishing at level n is a p^n multiple in the integral Hom group. -/
theorem levelDivision : LevelDivisionStatement.{u} := by
  intro p hp k hk hc hperf G H f n hf
  obtain ⟨D, _⟩ := finiteDieudonne.{u} p
  let d := D k
  have h (x : (d.system H).limit.X) : (d.system G).ev n ((d.pull f).val x) = 0 := by
    rw [d.ev_pull, hf, map_zero]
    rfl
  obtain ⟨s, hs⟩ := divideIntertwiner (d.pull f) n fun x =>
    ((d.system G).ev_eq_zero_iff n _).mp (h x)
  refine ⟨(d.homEquiv G H).symm s, (d.homEquiv G H).injective ?_⟩
  rw [map_nsmul, LinearEquiv.apply_symm_apply]
  exact hs

end Langlands.PDivisibleGroup
