import Langlands.Stabilization.Descent.DescentElimination

/-! # Weyl orbit count and identification of the unipotent sum -/

namespace Langlands.Stabilization.Descent

open Global DescentIdentity DescentAssembly
open scoped Classical

namespace DescentAssembly.Family.Forget

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {P : DescentPlaces F}
  {R : Finset P.D.Y} {Y : Family P V R} {d : R} {E : Expansion F V} (L : Y.Forget d E)

private theorem count (h : Y.Indices d) :
    Nat.card {k // L.q k = L.q h} * Nat.card (Y.o h.val).weyl *
      Nat.card (E.Outer (L.q h)) = Nat.card E.Weyl := by
  let _ := L.act
  have he := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup E.Weyl h)
  obtain ⟨e⟩ := L.kernel h
  rw [Nat.card_prod, L.orbit, Subgroup.card_eq_card_quotient_mul_card_subgroup (L.outer h).ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ (L.surj h)).toEquiv,
    Nat.card_congr e, mul_comm (Nat.card (E.Outer (L.q h))), ← mul_assoc] at he
  exact he

private theorem coefficient_eq (he : E.Ordinary) (j : E.Index) :
    E.coefficient j = (E.tau j)⁻¹ * (Nat.card (E.Outer j) : ℚ)⁻¹ := by
  cases j with
  | inl j =>
    simp only [Expansion.coefficient, Expansion.tau, Expansion.Outer, (he j).1,
      Coefficient.kottwitzCoefficient, (he j).2, one_mul]
  | inr _ => simp [Expansion.coefficient, Expansion.tau, Expansion.Outer]

private theorem factor_eq (he : E.Ordinary) (h : Y.Indices d) :
    (Nat.card {k // L.q k = L.q h} : ℂ) * (Y.o h.val).factor =
      (Nat.card E.Weyl : ℂ) * (E.coefficient (L.q h) : ℂ) := by
  have : Finite (E.Outer (L.q h)) := Finite.of_surjective (L.outer h) (L.surj h)
  have hn : (Nat.card (E.Outer (L.q h)) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := E.Outer (L.q h))).ne'
  rw [Occurrence.factor, L.measure, coefficient_eq he, ← L.count h]
  push_cast
  field_simp

private theorem fibre_sum (he : E.Ordinary) (b : E.Index → ℂ) (j : E.Index) :
    (∑ h : {h // L.q h = j}, (Y.o h.val.val).factor * b (L.q h.val)) =
      (Nat.card E.Weyl : ℂ) * ((E.coefficient j : ℂ) * b j) := by
  obtain ⟨h, rfl⟩ := L.onto j
  let D := {k // L.q k = L.q h}
  let : Nonempty D := ⟨⟨h, rfl⟩⟩
  have hn : (Nat.card D : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := D)).ne'
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum]
  trans ∑ _k : D, (Nat.card E.Weyl : ℂ) * ((E.coefficient (L.q h) : ℂ) * b (L.q h))
  · apply Finset.sum_congr rfl
    intro k _
    have e := L.factor_eq he k.val
    rw [k.property] at e
    rw [← mul_assoc, e, mul_assoc, k.property]
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]

end DescentAssembly.Family.Forget

theorem descentElimination : DescentEliminationStatement := by
  intro hi F _ _ P V R Y d E L
  refine ⟨L.count, ?_⟩
  intro he W a f hx
  suffices hy : Y.X W d a = (Nat.card E.Weyl : ℂ) * E.endoscopic f from
    ⟨hy, fun e => by rw [hy, e]⟩
  rw [Family.X, (hi (F := F)).2 V E |>.2, LinearMap.sum_apply, Finset.mul_sum]
  simp only [hx, LinearMap.smul_apply, smul_eq_mul]
  rw [← Fintype.sum_fiberwise L.q]
  exact Finset.sum_congr rfl fun j _ => L.fibre_sum he (fun k => E.transfer k f) j

end Langlands.Stabilization.Descent
