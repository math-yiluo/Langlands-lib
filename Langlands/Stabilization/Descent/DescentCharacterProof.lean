import Langlands.Stabilization.Descent.DescentCharacter
import Langlands.Stabilization.Descent.DescentProjectionProof

/-! # Comparing the dual characters and descending their product -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy DescentDiagram

universe u v

private theorem centralDefect {Γ : Type u} [Group Γ] (D : CoeffComplex Γ)
    {H : Type u} [Group H] [MulDistribMulAction Γ H] (j : D.B →* H)
    (s : D.B) (σ : Γ) (m : H) (hm : Commute m (j s))
    (ha : j (D.β σ s) = m * (σ • j s) * m⁻¹)
    (hc : boundary Γ (j s) σ ∈ Subgroup.center H) :
    j (s / D.β σ s) = boundary Γ (j s) σ := by
  calc
    _ = m * boundary Γ (j s) σ * m⁻¹ := by
      rw [map_div, div_eq_mul_inv, ha, boundary, ← mul_assoc m, hm.eq]
      group
    _ = _ := by rw [Subgroup.mem_center_iff.mp hc, mul_inv_cancel_right]

theorem descentCharacter : DescentCharacterStatement.{u, v} := by
  intro Γ _ _ D _ H _ _ j s m _ hker hl hm ha hc
  let a : Γ → D.B := fun σ => s / D.β σ s
  have hj (σ : Γ) : j (a σ) = boundary Γ (j s) σ :=
    centralDefect D j s σ (m σ) (hm σ) (ha σ s) (hc σ)
  have hg (σ : Γ) : D.g (a σ) = 1 := by
    apply hker
    change j (a σ) ∈ Subgroup.center H
    rw [hj]
    exact hc σ
  have hfixed (σ : Γ) : D.γ σ (D.g s) = D.g s := by
    have h := hg σ
    rw [show a σ = s / D.β σ s from rfl, map_div, D.naturalG, div_eq_one] at h
    exact h.symm
  let z : D.cycles := ⟨(1, a, 1), by
    refine ⟨IsLocallyConstant.one, (IsLocallyConstant.const s).div hl, ?_, ?_, ?_⟩
    · intros
      simp
    · intro σ τ
      change D.β σ (a τ) * a σ = D.f 1 * a (σ * τ)
      simp only [a, map_div, map_mul, map_one, one_mul]
      rw [mul_comm, div_mul_div_cancel]
      rfl
    · intro σ
      change D.γ σ 1 = D.g (a σ) * 1
      rw [hg, map_one, one_mul]⟩
  let t : D.cycles := ⟨(1, 1, D.g s), by
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩ <;> simp [hfixed]⟩
  -- The middle component of the total boundary is β σ s / s, the inverse of a σ.
  have hd : D.boundary (1, s) = (t / z).val := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext w
      simp [CoeffComplex.boundary, t, z]
    · funext σ
      change D.f 1 * D.β σ s / s = 1 / a σ
      simp [a]
    · change D.g s = D.g s / 1
      rw [div_one]
  have hclass : D.classOf (t / z) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, hd⟩
  rw [map_div, div_eq_one] at hclass
  refine ⟨hfixed, z, t, rfl, rfl, fun σ => ⟨rfl, hj σ⟩, rfl, hclass.symm, ?_⟩
  intro Q₁ Q₂ Q₃ _ _ _ _ _ _ _ _ _ R A G _ _ p q pair ω₁ ω₂ ω i i' k k'
    h₁ h₂ hi hi' hk hk' hag hu hu'
  have hpull (x : A) : ω₁ (p x) = pair (D.classOf z) x := by rw [h₁, hclass]
  have hcompat : R.Compatible ω₁ ω₂ 1 := by
    refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
    · rw [← hi, ← hi', hpull, h₂, hag]
    · rw [← hk, hpull, hu]
      rfl
    · rw [← hk', h₂, hu']
      rfl
  refine ⟨hpull, hcompat, ?_⟩
  have h := (descentProjection Q₁ Q₂ Q₃ R ℂˣ ω₁ ω₂ 1).1.mp hcompat
  have hcomb (x : Q₁ × Q₂ × Q₃) : combine ω₁ ω₂ 1 x = ω₁ x.1 * ω₂ x.2.1 :=
    mul_one _
  simp only [hcomb] at h
  exact h

end Langlands.Stabilization.Descent
