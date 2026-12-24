import Langlands.Endoscopy.TransferFactor.WeilCoherenceReduction
import Langlands.Endoscopy.TransferFactor.SplittingChangeReduction

/-! # Proof that coherence of the χ-data embeddings gives the class and value of `Δ_III₂`

`Weil.deltaIIITwoFromCoherence` proves `Weil.DeltaIIITwoFromCoherenceStatement`. The general
lemmas, for an arbitrary matrix model, are: coherence on both sides makes every `Δ_III₂` function
`a` a cocycle (`isDualCocycle_of_coherent`) with a single class
(`exists_coboundary_of_coherent`), and then a torus pairing has a single value on these
functions (`isDeltaIIITwoValue_unique`, `deltaIIITwo_eq_of_cocycleClass`).
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Multiplicative Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data
open Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

universe u v w x y z

section DeltaIIITwo

private theorem comm_aux {G : Type*} [CommGroup G] (h a d g : G) :
    h * a * d * g⁻¹ = a * (d * (h⁻¹ * g)⁻¹) := by
  rw [mul_inv_rev, inv_inv]
  ac_rfl

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
  {ι : Type v} {ιH : Type y} [Fintype ι] [Fintype ιH]
  {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y) (b : P.Base) (PH : RootPairing ιH ℤ X Y) (bH : PH.Base)
  {Γ : Type z} [Group Γ] (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
  (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n)
  (x : ι → Multiplicative ℂ →* ComplexGL L.n) (xH : ιH → Multiplicative ℂ →* ComplexGL L.n)
  (s₀ sH : W → ComplexGL L.n)

/-- With coherent χ-data embeddings on both sides, every `Δ_III₂` function `a` is a cocycle. -/
theorem isDualCocycle_of_coherent
    (hG : IsChiEmbeddingCoherent L.group P b ρX ρY q χ j x s₀)
    (hH : IsChiEmbeddingCoherent D.group PH bH ρX ρY q χ j xH sH)
    (c : W → Multiplicative Y →* ℂˣ)
    (hc : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c) :
    IsDualCocycle q ρY c := by
  obtain ⟨hsG, -, cG, cH, hcG, hcH, hrel⟩ := hc
  intro w w'
  apply hsG.injective
  calc j (c (w * w')) = cH (w * w') * (cG (w * w'))⁻¹ := by rw [hrel, mul_inv_cancel_right]
    _ = (j (c w) * cG w) * (j (c w') * cG w') * (cG w * cG w')⁻¹ := by
        rw [hH.1 cH hcH w w', hG.1 cG hcG w w', hrel w, hrel w']
    _ = j (c w) * (cG w * j (c w') * (cG w)⁻¹) := by group
    _ = j (c w * dualAct q ρY w (c w')) := by
        rw [IsChiEmbedding.conj_torus q ρY ρX hcG, map_mul]

/-- With coherent χ-data embeddings on both sides, any two `Δ_III₂` functions differ by a
coboundary. -/
theorem exists_coboundary_of_coherent
    (hG : IsChiEmbeddingCoherent L.group P b ρX ρY q χ j x s₀)
    (hH : IsChiEmbeddingCoherent D.group PH bH ρX ρY q χ j xH sH)
    (c₁ c₂ : W → Multiplicative Y →* ℂˣ)
    (hc₁ : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c₁)
    (hc₂ : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c₂) :
    ∃ t, ∀ w, c₂ w = c₁ w * (dualAct q ρY w t * t⁻¹) := by
  obtain ⟨hsG, -, cG₁, cH₁, hcG₁, hcH₁, hrel₁⟩ := hc₁
  obtain ⟨-, -, cG₂, cH₂, hcG₂, hcH₂, hrel₂⟩ := hc₂
  obtain ⟨hG', hconjG⟩ := hG.2 cG₁ cG₂ hcG₁ hcG₂
  obtain ⟨hH', hconjH⟩ := hH.2 cH₁ cH₂ hcH₁ hcH₂
  refine ⟨hH'⁻¹ * hG', fun w => hsG.injective ?_⟩
  calc j (c₂ w) = cH₂ w * (cG₂ w)⁻¹ := by rw [hrel₂, mul_inv_cancel_right]
    _ = j hH' * (j (c₁ w) * cG₁ w) * (j hH')⁻¹ * (j hG' * cG₁ w * (j hG')⁻¹)⁻¹ := by
        rw [hconjH, hconjG, hrel₁]
    _ = j hH' * j (c₁ w) * (cG₁ w * j (hH'⁻¹ * hG') * (cG₁ w)⁻¹) * (j hG')⁻¹ := by
        rw [map_mul, map_inv j hH']; group
    _ = j hH' * j (c₁ w) * j (dualAct q ρY w (hH'⁻¹ * hG')) * (j hG')⁻¹ := by
        rw [IsChiEmbedding.conj_torus q ρY ρX hcG₁]
    _ = j (hH' * c₁ w * dualAct q ρY w (hH'⁻¹ * hG') * hG'⁻¹) := by
        rw [map_mul, map_mul, map_mul, map_inv j hG']
    _ = j (c₁ w * (dualAct q ρY w (hH'⁻¹ * hG') * (hH'⁻¹ * hG')⁻¹)) :=
        congrArg j (comm_aux (G := Multiplicative Y →* ℂˣ) hH' (c₁ w) _ hG')

/-- If every `Δ_III₂` function is a cocycle and any two differ by a coboundary, then a torus
pairing gives at most one value of `Δ_III₂`. -/
theorem isDeltaIIITwoValue_unique {T : Type*} [CommGroup T]
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T)
    (hcoc : ∀ c, IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c →
      IsDualCocycle q ρY c)
    (hcls : ∀ c₁ c₂, IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c₁ →
      IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c₂ →
      ∃ t, ∀ w, c₂ w = c₁ w * (dualAct q ρY w t * t⁻¹))
    {v₁ v₂ : ℂˣ}
    (h₁ : IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v₁)
    (h₂ : IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v₂) :
    v₁ = v₂ := by
  obtain ⟨-, -, -, hpair, c₁, hc₁, rfl⟩ := h₁
  obtain ⟨-, -, -, -, c₂, hc₂, rfl⟩ := h₂
  obtain ⟨t, ht⟩ := hcls c₁ c₂ hc₁ hc₂
  have hfun : c₂ = c₁ * fun w => dualAct q ρY w t * t⁻¹ := funext ht
  rw [hfun, hpair.map_mul _ _ (hcoc c₁ hc₁) (isDualCocycle_coboundary q ρY t), hpair.coboundary t]
  simp

/-- Under the same hypotheses, `deltaIIITwo` equals every value of `Δ_III₂`. -/
theorem deltaIIITwo_eq_of_cocycleClass {T : Type*} [CommGroup T]
    (pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ) (γT : T)
    (hcoc : ∀ c, IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c →
      IsDualCocycle q ρY c)
    (hcls : ∀ c₁ c₂, IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c₁ →
      IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH c₂ →
      ∃ t, ∀ w, c₂ w = c₁ w * (dualAct q ρY w t * t⁻¹))
    {v : ℂˣ} (hv : IsDeltaIIITwoValue D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH v) :
    deltaIIITwo D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH = v :=
  isDeltaIIITwoValue_unique D P b PH bH ρX ρY q χ j x xH s₀ sH pair γT hcoc hcls
    (isDeltaIIITwoValue_deltaIIITwo D P b PH bH ρX ρY q pair γT χ j x xH s₀ sH ⟨v, hv⟩) hv

end DeltaIIITwo

namespace Weil

/-- Coherence of the χ-data embeddings on both sides at admissible choices gives the cocycle
property and class of `a` and the uniqueness of the value of `Δ_III₂`. -/
theorem deltaIIITwoFromCoherence : DeltaIIITwoFromCoherenceStatement.{u} := by
  intro hcoh
  refine ⟨?_, ?_⟩
  · intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
      hdata γH γG c hreg hc
    obtain ⟨hG, hH⟩ := hcoh F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c
      hreg hc
    exact ⟨fun a ha => isDualCocycle_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a ha,
      fun a₁ a₂ h₁ h₂ => exists_coboundary_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a₁ a₂
        h₁ h₂⟩
  · intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
      hdata γH γG c hreg hc v hv
    obtain ⟨hG, hH⟩ := hcoh F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c
      hreg hc
    exact deltaIIITwo_eq_of_cocycleClass D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun a ha => isDualCocycle_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a ha)
      (fun a₁ a₂ h₁ h₂ => exists_coboundary_of_coherent D _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH a₁ a₂
        h₁ h₂) hv

end Weil

end Langlands.Endoscopy.TransferFactor
