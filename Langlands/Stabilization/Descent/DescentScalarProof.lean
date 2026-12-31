import Langlands.Stabilization.Descent.DescentScalar
import Langlands.Stabilization.Coefficient.ComparisonProof

/-! # Evaluation of the scalar on a single triple -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentRefinement DescentAssembly DescentIndividual
open Endoscopy.TwistedConjugacy
open scoped Classical

namespace DescentScalar

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

private theorem read_coefficient (E : Expansion F V) (τ₀ : ℚ) (j : E.Index) (h : Regular E τ₀ j) :
    let a := numbers E τ₀ j
    a.child ≠ 0 ∧ coefficient E j * Nat.card (E.outer j) =
      a.det⁻¹ * a.ambient * a.child⁻¹ * (a.quotient : ℚ)⁻¹ * a.overlap := by
  cases j with
  | inr j =>
    change τ₀ ≠ 0 at h
    simp [numbers, coefficient, Expansion.outer, h, mul_inv_cancel₀]
  | inl j =>
    let A := (E.family.term j).globalData
    let D := (E.family.datum j).datum
    obtain ⟨_, _, _, hpos, _, he, _⟩ := Coefficient.mwArthurCoefficient A h.1 h.2
    have hd : Coefficient.j A ≠ 0 := left_ne_zero_of_mul (he ▸ hpos.ne')
    have ht : A.H.tau ≠ 0 := by
      intro ht
      exact hpos.ne' (by simp [Coefficient.ksCoefficient, ht])
    have ho : (Nat.card D.Out : ℚ) ≠ 0 := by
      intro ho
      apply hpos.ne'
      change Coefficient.ksAmbient A * (Nat.card D.Out : ℚ)⁻¹ * A.H.tau⁻¹ = 0
      rw [ho, inv_zero, mul_zero, zero_mul]
    refine ⟨ht, ?_⟩
    change Coefficient.mwCoefficient A * Nat.card D.Out = (Coefficient.j A)⁻¹ * A.G.tau *
      A.H.tau⁻¹ * (Coefficient.componentOrder (Coefficient.centralQuotient D) : ℚ)⁻¹ *
      Coefficient.componentOrder (Coefficient.overlap D)
    rw [← inv_mul_cancel_left₀ hd (Coefficient.mwCoefficient A), ← he,
      Coefficient.ksCoefficient, Coefficient.ksAmbient]
    generalize Coefficient.componentOrder (Coefficient.centralQuotient D) = n
    generalize Coefficient.componentOrder (Coefficient.overlap D) = s
    change _ * (_ * (Nat.card D.Out : ℚ)⁻¹ * _) * _ = _
    field_simp

private theorem lifts {Γ Q : Type} [Group Γ] [Group Q] [Finite Q] [MulDistribMulAction Γ Q]
    (hl : DescentXiLiftStatement) (m : ℕ) (hm : Nat.card (fixedGroup Γ Q) = m) (b : ℂ) :
    LiftComparison (Γ := Γ) (Q := Q) m b (m * b) := by
  intro U Q₁ C X _ _ _ _ _ _ _ _ _ _ T k l
  have h : k * l = m := (hl T).2.2.trans hm
  have hm' : m ≠ 0 := hm ▸ Nat.card_pos.ne'
  have hk : k ≠ 0 := left_ne_zero_of_mul (h ▸ hm' : k * l ≠ 0)
  have ht : l ≠ 0 := right_ne_zero_of_mul (h ▸ hm' : k * l ≠ 0)
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have ht' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [← h, Nat.cast_mul, mul_inv]
  · rw [← h, Nat.cast_mul]
    field_simp
  · rw [← h, Nat.cast_mul]
    constructor
    · intro he
      by_cases hb : b = 0
      · exact Or.inr hb
      have he' := mul_right_cancel₀ ht' (mul_right_cancel₀ hb he)
      have hs : (k : ℂ) * k = 1 :=
        (congrArg (fun x : ℂ => x * k) he').trans (inv_mul_cancel₀ hk')
      have hs' : k * k = 1 := by exact_mod_cast hs
      exact Or.inl (Nat.eq_one_of_dvd_one ⟨k, hs'.symm⟩)
    · rintro (hk1 | hb) <;> simp [*]

private lemma weighted (E : Expansion F V) (j : E.Index)
    (D : Endoscopy.Weighted.OrbitalGerm.Dist (E.S.input (E.child j).val).ordinary)
    (f : (E.S.input E.i).ordinary.Q) :
    E.weighted j D f = (coefficient E j : ℂ) * D (transfer E j f) := by
  cases j with
  | inl j => rfl
  | inr j =>
    simp [Expansion.weighted, coefficient, transfer]
    rfl

private lemma multiply (a : Numbers) (i : ℚ) (o m w : ℕ) (vol : ℝ) (z : ℂ)
    (ht : a.child ≠ 0)
    (hi : i * o = a.det⁻¹ * a.ambient * a.child⁻¹ * (a.quotient : ℚ)⁻¹ * a.overlap) :
    (o : ℂ) * ((i : ℂ) * ((w : ℂ) * m * (m * (↑((a.child : ℝ) * vol⁻¹) * z)))) =
    (m : ℂ)^2 * ((a.constant vol : ℂ) * w * z) := by
  have hc : (a.child : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [← mul_assoc, mul_comm (o : ℂ), ← Rat.cast_natCast (α := ℂ) o, ← Rat.cast_mul, hi,
    Numbers.constant, Tamagawa.descentConstant]
  push_cast
  field_simp

end DescentScalar

open DescentScalar

set_option maxHeartbeats 1600000 in
theorem descentScalar : DescentScalarStatement := by
  refine ⟨read_coefficient, ?_⟩
  intro hc hf hx hl F _ _ V E L p t f P R Y h M r vol j q D K g a m b
    hreg ht hC hW hcover I G _ _ _ _ U C diagram proj
  obtain ⟨ew⟩ := hW
  obtain ⟨hτ, hi⟩ := read_coefficient E D.model.ambient.tau j hreg
  have hn : K.Normalized q := t.2.property.1.1
  obtain ⟨e⟩ := (hf hc K q hn C diagram).2.1
  have haux := (hx hc hf E.P (E.child j) K q hn D (E.R (E.child j).val) C diagram proj).2
    t.2.property.2.1 t.2.property.2.2
  have hb : DescentXi.base D g = b := by
    change (D.model.ambient.tau : ℂ) * (D.model.central.tau : ℂ)⁻¹ *
      D.stableUnipotent (D.descent ((E.S.input (E.child j).val).stable.classOf g)) = b
    rw [mul_assoc, hcover]
    unfold b
    rw [ht]
    push_cast
    rw [mul_assoc]
  have hv : E.values j q.classOf g = (m : ℂ) * b := by
    change D.auxiliary (E.R (E.child j).val) g = _
    rw [haux.1, LinearMap.smul_apply, smul_eq_mul, hb]
  have he : E.values j q.classOf g = (m : ℂ)⁻¹ * b ↔ m = 1 ∨ b = 0 := by
    rw [← hb]
    exact haux.2.2.2 g
  refine ⟨?_, he, ?_, ?_, ?_⟩
  · change D.auxiliary (E.R (E.child j).val) g = _
    rw [haux.2.1, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hb]
  · rw [hv]
    exact lifts hl m (Nat.card_congr e) b
  · have hval : L.contribution p t f = (Nat.card (E.outer j) : ℂ) *
        ((coefficient E j : ℂ) * ((Nat.card ((E.B j).central q.mu) : ℂ) * m *
          E.values j q.classOf g)) := by
      simp only [Expansion.Torus.contribution, LinearMap.smul_apply, smul_eq_mul, weighted,
        DescentMarking.weight]
      rfl
    rw [hval, hv, hC, Nat.card_congr ew]
    exact multiply a _ _ _ _ vol r.second hτ hi
  · intro hgood
    refine ⟨⟨ew⟩, a.det, a.ambient, vol, a.child, a.quotient, a.overlap, ?_, hC, ?_, ?_⟩
    · exact_mod_cast hτ
    · simpa only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast] using
        congrArg (fun x : ℚ => (x : ℝ)) hi
    · rw [he.mpr hgood]
      unfold b
      ring

end Langlands.Stabilization.Descent
