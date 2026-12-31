import Langlands.Stabilization.Descent.DescentReduction
import Langlands.Stabilization.Descent.DescentAuxiliaryProof
import Langlands.Stabilization.Descent.DescentTransferProof
import Langlands.Stabilization.Descent.DescentVanishingProof

/-! # Proof of the reduction of the double average to the parameter restrictions -/

namespace Langlands.Stabilization.Descent

open DescentDiagram

universe u v w t

/-- At a fixed auxiliary set, nonvanishing forces a parameter with the three
specified restrictions and makes every weighted summand equal to the base value. -/
theorem descentReduction : DescentReductionStatement.{u,v,w,t} := by
  intro D _ U _ _ B Y I _ _ _ ω ωH M V L
  constructor
  · intro hD
    simp [descentAverage]
  intro A _ _ e Q₁ Q₂ Q₃ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R a b c X cls triple r ω₁ ω₂ W base
    hM ho hex him hr hd hcmp P J dual p hdual hp
  have haux (d : D) := descentAuxiliary B (Y d) I ω ωH M V (U d) (L d) hM ho
  choose σ hratio hsummand using fun d => (haux d).2.2.2.exists
  obtain ⟨⟨qInf, q₀⟩, ⟨hproject, hq, hker, _, hopen⟩, _⟩ := hex
  -- Project the factor inclusions and recover the original maps into Q.
  let i₁ := R.project.comp (MonoidHom.inl Q₁ (Q₂ × Q₃))
  let i₂ := R.project.comp ((MonoidHom.inr Q₁ (Q₂ × Q₃)).comp (MonoidHom.inl Q₂ Q₃))
  let i₃ := R.project.comp ((MonoidHom.inr Q₁ (Q₂ × Q₃)).comp (MonoidHom.inr Q₂ Q₃))
  have hprod (x : Q₁ × Q₂ × Q₃) : q₀ (R.project x) = a x.1 * b x.2.1 * c x.2.2 := hq x
  have ha : q₀.toMonoidHom.comp i₁ = a.toMonoidHom := by
    refine MonoidHom.ext fun x => ?_
    change q₀ (R.project (x, 1, 1)) = a x
    simp [hprod]
  have hb : q₀.toMonoidHom.comp i₂ = b.toMonoidHom := by
    refine MonoidHom.ext fun x => ?_
    change q₀ (R.project (1, x, 1)) = b x
    simp [hprod]
  have hc : q₀.toMonoidHom.comp i₃ = c.toMonoidHom := by
    refine MonoidHom.ext fun x => ?_
    change q₀ (R.project (1, 1, x)) = c x
    simp [hprod]
  -- The component comparisons are available only after character agreement.
  have hη : ω = ωH → ∃ η : R.Infinity →ₜ* ℂˣ,
      η.toMonoidHom.comp i₁ = ω₁.toMonoidHom ∧ η.toMonoidHom.comp i₂ = ω₂.toMonoidHom ∧
      η.toMonoidHom.comp i₃ = 1 ∧ ∀ d, (Y d).value = (↑(η (qInf (e d)))⁻¹ : ℂ) • base.value := by
    intro hw
    obtain ⟨hcompat, C, h₁, h₂⟩ := hcmp hw
    have hrep (d : D) : qInf (e d) = R.project (triple (r d)) := by
      rw [← hr]
      exact hproject (r d)
    obtain ⟨η, ⟨he, h₅, _⟩, _⟩ := descentTransfer D A e Q₁ Q₂ Q₃ R qInf ω₁ ω₂ hcompat W B Y
      base C (fun d => triple (r d)) hd hrep h₁ h₂
    refine ⟨η, MonoidHom.ext ?_, MonoidHom.ext ?_, MonoidHom.ext ?_, h₅⟩
    · intro x
      change η (R.project (x, 1, 1)) = ω₁ x
      simp [he]
    · intro x
      change η (R.project (1, x, 1)) = ω₂ x
      simp [he]
    · intro x
      change η (R.project (1, 1, x)) = 1
      simp [he]
  rw [← ha, ← hb, ← hc] at hp
  have hvan := descentVanishing D U B.Q (fun d => (L d).summand) (fun d => (Y d).value)
    base.value I ω ωH M V (fun d => (L d).rep) σ (fun d => (haux d).1) hM
    (fun x hx d => (haux d).2.1 x hx) hratio hsummand
    A e R.Infinity Q qInf q₀ Q₁ Q₂ Q₃ i₁ i₂ i₃ ω₁.toMonoidHom ω₂.toMonoidHom
    hker (hopen him) hη P J dual p hdual hp
  rw [ha, hb, hc] at hvan
  refine ⟨fun hne => ?_, hvan.2⟩
  obtain ⟨hw, hbase, hj⟩ := hvan.1 hne
  refine ⟨hw, ?_, hj⟩
  intro d u
  rw [hsummand, hratio, DFunLike.congr_fun hw ((L d).rep u), div_self',
    Units.val_one, one_smul, hbase]

end Langlands.Stabilization.Descent
