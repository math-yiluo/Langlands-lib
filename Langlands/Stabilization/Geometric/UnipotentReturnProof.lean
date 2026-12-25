import Langlands.Stabilization.Geometric.UnipotentReturn
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # Regrouping unipotent integrals after splitting -/

universe u v w t

namespace Langlands.Stabilization.Geometric

open Finset

private theorem sum_levi_intervals {Λ : Type u} [PartialOrder Λ]
    [LocallyFiniteOrderBot Λ] [LocallyFiniteOrder Λ] (G : Λ) (g : Λ → Λ → ℂ) :
    (∑ M ∈ Iic G, ∑ L ∈ Icc M G, g M L) =
      ∑ L ∈ Iic G, ∑ M ∈ Iic L, g M L := by
  classical
  have h (M : Λ) : Icc M G = (Iic G).filter (M ≤ ·) := by
    ext L
    simp [and_comm]
  simp_rw [h, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun L hL => ?_
  rw [← sum_filter]
  have he : (Iic G).filter (· ≤ L) = Iic L := by
    ext M
    simp only [mem_filter, mem_Iic]
    exact and_iff_right_of_imp fun hML => hML.trans (mem_Iic.mp hL)
  rw [he]

/-- In a triangular family of weighted expansions, independence is needed
only for the diagonal terms. -/
private theorem unique_levi_coefficients {Λ : Type u} [PartialOrder Λ]
    [LocallyFiniteOrderBot Λ] {U : Λ → Type v} [∀ M, Fintype (U M)]
    {Test : Λ → Type t} (W : Λ → ℂ) (hW : ∀ G, W G ≠ 0)
    (J : ∀ G M, U M → Test G → ℂ) (hJ : ∀ G, LinearIndependent ℂ (J G G))
    (a c : ∀ M, U M → ℂ)
    (h : ∀ G (f : Test G),
      (∑ M ∈ Iic G, W M / W G * ∑ x, a M x * J G M x f) =
       ∑ M ∈ Iic G, W M / W G * ∑ x, c M x * J G M x f) :
    ∀ G x, a G x = c G x := by
  intro G
  induction G using (wellFounded_lt (α := Λ)).induction with
  | h G ih =>
    refine (Fintype.linearIndependent_iffₛ.mp (hJ G)) (a G) (c G) ?_
    ext f
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
    have hp : (∑ M ∈ Iio G, W M / W G * ∑ x, a M x * J G M x f) =
        ∑ M ∈ Iio G, W M / W G * ∑ x, c M x * J G M x f := by
      refine sum_congr rfl fun M hM => ?_
      rw [show a M = c M from funext (ih M (mem_Iio.mp hM))]
    have he := h G f
    rw [← sum_Iio_add_eq_sum_Iic, ← sum_Iio_add_eq_sum_Iic, hp, div_self (hW G),
      one_mul, one_mul] at he
    exact add_left_cancel he

/-- Recover the original coefficients from the enlarged coefficients
and the splitting of the noninvariant weighted orbital integrals. -/
theorem unipotentReturn : UnipotentReturnStatement.{u,v,w,t} := by
  intro Λ _ _ _ U _ U' _ Test W hW a b J J' r ind h hsplit hJ
  let c (L : Λ) (x : U L) := ∑ M ∈ Iic L, W M / W L *
    ∑ y, b M y * r M L y * ind M L y x
  refine unique_levi_coefficients W hW J hJ a c ?_
  intro G f
  rw [h G f]
  let g (M L : Λ) := W M / W G * ∑ y, b M y * r M L y *
    ∑ x, ind M L y x * J G L x f
  trans ∑ M ∈ Iic G, ∑ L ∈ Icc M G, g M L
  · refine sum_congr rfl fun M hM => ?_
    simp_rw [hsplit G M (mem_Iic.mp hM), mul_sum]
    rw [sum_comm]
    simp only [g, mul_sum, mul_assoc]
  rw [sum_levi_intervals]
  refine sum_congr rfl fun L _ => ?_
  simp only [c, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := Iic L)]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_comm (s := (univ : Finset (U L))) (t := (univ : Finset (U' M)))]
  have hw : W M / W G = W L / W G * (W M / W L) := by
    rw [div_mul_div_comm, mul_comm (W G), mul_div_mul_left _ _ (hW L)]
  simp only [g, hw, mul_sum, mul_assoc]

end Langlands.Stabilization.Geometric
