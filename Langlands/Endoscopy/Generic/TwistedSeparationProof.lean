import Langlands.Endoscopy.Generic.TwistedSeparation

/-! # Spectral separation for the twisted fibers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Polynomial

universe g h f k

namespace TwistedSeparation
variable {F : Type f} [Field F] {n : ℕ}

private theorem eval {M N Z : Matrix (Fin n) (Fin n) F} (hz : M * Z = Z * N) (q : F[X]) :
    aeval M q * Z = Z * aeval N q := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact Algebra.commutes _ _
  | add p q hp hq => rw [map_add, map_add, add_mul, hp, hq, mul_add]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval M), map_mul (aeval N), aeval_X, aeval_X, mul_assoc, hz,
      ← mul_assoc, ih, mul_assoc]

private theorem powers (K : Type k) [NormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [Algebra F K] {M N B : Matrix (Fin n) (Fin n) F}
    (hm : ∀ z : K, aeval z M.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖)
    (hn : ∀ z : K, aeval z N.charpoly = 0 → ‖z - 1‖ < ‖(2 : K)‖)
    (hb : M * (M * B) = B * N * N) : M * B = B * N := by
  let q := N.charpoly.comp (-X)
  have hcop : IsCoprime M.charpoly q := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F K _ _).mpr
    intro z
    by_contra! he
    have hneg : aeval (-z) N.charpoly = 0 := by simpa [q, aeval_comp] using he.2
    have hlt := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (z - 1) (-z - 1))
      (max_lt (hm z he.1) (hn (-z) hneg))
    rw [show z - 1 + (-z - 1) = -(2 : K) by ring, norm_neg] at hlt
    exact lt_irrefl _ hlt
  let Z := M * B - B * N
  have hz : M * Z = Z * (-N) := by
    unfold Z
    rw [mul_sub, hb, mul_neg, sub_mul, neg_sub, mul_assoc M]
  obtain ⟨s, t, hst⟩ := hcop
  have hq : aeval (-N) q = (0 : Matrix (Fin n) (Fin n) F) := by
    simp [q, aeval_comp, Matrix.aeval_self_charpoly]
  apply sub_eq_zero.mp
  change Z = 0
  calc
    Z = aeval M (s * M.charpoly + t * q) * Z := by rw [hst, map_one, one_mul]
    _ = 0 := by
      rw [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_mul, mul_assoc,
        eval hz q, hq, mul_zero, mul_zero]

end TwistedSeparation

theorem twistedSeparation : TwistedSeparationStatement.{g,h,f,k} := by
  intro G _ H _ θ ι V F _ K _ _ _ _ n ρ ht hi hfix hr hs
  have hι (m : H) : θ (ι m) = ι m := (hfix _).mpr ⟨m, rfl⟩
  have h (m : H) (hm : m ∈ V) (l : H) (hl : l ∈ V) (g : G) :
      g * ι l * (θ g)⁻¹ = ι m ↔ ∃ j : H, ι j = g ∧ j⁻¹ * m * j = l := by
    constructor
    · intro he
      have he₁ : g * ι l = ι m * θ g := mul_inv_eq_iff_eq_mul.mp he
      have he₂ : θ g * ι l = ι m * g := by
        simpa only [map_mul, ht g, hι] using congrArg θ he₁
      have he₃ : ι m * (ι m * g) = g * ι l * ι l := by
        rw [← he₂, ← mul_assoc, ← he₁]
      have he₄ : ι m * g = g * ι l := by
        apply hr
        rw [map_mul, map_mul]
        apply Units.ext
        apply TwistedSeparation.powers K (B := (ρ g).val) (hs m hm) (hs l hl)
        have he' := congrArg ρ he₃
        simp only [map_mul] at he'
        exact congrArg Units.val he'
      obtain ⟨j, rfl⟩ := (hfix g).mp (mul_left_cancel (he₁.symm.trans he₄.symm))
      refine ⟨j, rfl, hi ?_⟩
      rw [map_mul, map_mul, map_inv, mul_assoc, he₄, inv_mul_cancel_left]
    · rintro ⟨j, rfl, rfl⟩
      simp [hι, mul_assoc]
  refine ⟨h, ?_⟩
  intro x hx y hy hxy
  have he : (x.1⁻¹ * y.1) * ι y.2 * (θ (x.1⁻¹ * y.1))⁻¹ = ι x.2 := by
    calc
      _ = x.1⁻¹ * (y.1 * ι y.2 * (θ y.1)⁻¹) * θ x.1 := by simp [mul_assoc]
      _ = _ := by rw [← hxy]; group
  obtain ⟨j, hj, hm⟩ := (h _ hx.2 _ hy.2 _).mp he
  exact ⟨j, Prod.ext (by simp [hj]) hm⟩

end Langlands.Endoscopy.Generic
