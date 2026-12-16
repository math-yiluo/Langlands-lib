import Langlands.Endoscopy.Real.CorrectedPacketLiftStatement
import Langlands.Endoscopy.Real.RefinedComponentDescentProof
import Langlands.Endoscopy.Real.EvenOuterPacketStatement

/-! # The character correction of the stable coset sum -/

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

universe u v w s t d i

section
variable {A : Type v} [Group A] {C : Type t} [Group C] {q : C →* A} {η : q.ker →* ℂˣ}

private theorem twist_bijective (ε : A →* ℂˣ) :
    Function.Bijective (fun ρ : ComponentExtension q η => ρ.twist ε) := by
  constructor
  · intro ρ σ h
    apply Subtype.ext
    exact mul_left_cancel (a := ε.comp q) (congrArg Subtype.val h)
  · intro ρ
    refine ⟨ρ.twist ε⁻¹, Subtype.ext (MonoidHom.ext fun x => ?_)⟩
    exact mul_inv_cancel_left (ε (q x)) (ρ.val x)

private theorem twist_comm (ρ : ComponentExtension q η) (χ ε : A →* ℂˣ) :
    (ρ.twist χ).twist ε = (ρ.twist ε).twist χ :=
  Subtype.ext (MonoidHom.ext fun x => mul_left_comm (ε (q x)) (χ (q x)) (ρ.val x))

end

/-- Correcting the correspondence preserves separation and multiplies the stable
coset sum by the character at the component of the integrated action. -/
theorem correctedPacketLift : CorrectedPacketLiftStatement.{u,v,w,s,t,d,i} := by
  intro G _ _ A _ _ φ D _ C _ p hp q ε I _ η π R hR
  let F (k : I) (ρ : ComponentExtension q (η k)) := (ρ.twist ε).inflate p
  have hdesc := (refinedComponentDescent p hp q).2
  have hF (k : I) : Function.Bijective (F k) :=
    (hdesc (η k)).1.comp (twist_bijective ε)
  constructor
  · intro k
    obtain ⟨hrep, hj, hsep, hmatch⟩ := hR k
    have transport (τ σ : ComponentExtension (q.comp p) ((η k).comp (componentKernelMap p q)))
        (χ : A →* ℂˣ) (he : σ = τ.twist χ) :
        ∃ e : (R k τ).Space ≃L[ℂ] (R k σ).Space, ∀ g x,
          (R k σ).action g (e x) = (χ g.right : ℂ) • e ((R k τ).action g x) := by
      subst σ
      exact hmatch τ χ
    refine ⟨⟨fun ρ => hrep (F k ρ), fun ρ => hj (F k ρ),
      fun ρ σ h => (hF k).injective (hsep (F k ρ) (F k σ) h), ?_⟩, ?_⟩
    · intro ρ χ
      apply transport (F k ρ) (F k (ρ.twist χ)) χ
      unfold F
      rw [twist_comm ρ χ ε, (hdesc (η k)).2 (ρ.twist ε) χ]
    · intro ρ
      exact transport (ρ.inflate p) (F k ρ) ε ((hdesc (η k)).2 ρ ε)
  intro H _ _ μ f r z
  let c := ε (q (p r))⁻¹
  have hval (k : I) (ρ : ComponentExtension q (η k)) :
      ((F k ρ).val r⁻¹)⁻¹ = c⁻¹ * (ρ.val (p r)⁻¹)⁻¹ := by
    unfold c
    rw [map_inv (F k ρ).val, inv_inv, map_inv ε, inv_inv, map_inv ρ.val, inv_inv]
    rfl
  constructor
  · rintro ⟨S, b, hS, hb, rfl⟩
    refine ⟨S, fun k => (c : ℂ) * b k, hS, ?_, Finset.mul_sum ..⟩
    intro k hk
    obtain ⟨τ, hτ⟩ := hb k hk
    obtain ⟨ρ, rfl⟩ := (hF k).surjective τ
    refine ⟨ρ, ?_⟩
    have h := twistedTrace_scale H μ f hτ (c : ℂ)
    rw [hval, Units.val_mul, smul_smul, Units.mul_inv_cancel_left] at h
    exact h
  · rintro ⟨S, b, hS, hb, hsum⟩
    refine ⟨S, fun k => ((c⁻¹ : ℂˣ) : ℂ) * b k, hS, ?_, ?_⟩
    · intro k hk
      obtain ⟨ρ, hρ⟩ := hb k hk
      refine ⟨F k ρ, ?_⟩
      rw [hval, Units.val_mul, mul_smul]
      exact twistedTrace_scale H μ f hρ (c⁻¹ : ℂˣ)
    · rw [← Finset.mul_sum, ← hsum, Units.inv_mul_cancel_left]

end Langlands.Endoscopy.Real
