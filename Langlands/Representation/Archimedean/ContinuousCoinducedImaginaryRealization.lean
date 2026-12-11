import Langlands.Representation.Archimedean.ContinuousCoinducedHilbertCompletion

/-! # Unitary realizations at imaginary parameters -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Archimedean

open ContRepresentation MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped InnerProductSpace ENNReal

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P K : Subgroup G} [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  {π : ContRepresentation ℂ P V} {τ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}
  {d : ℕ} (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hτ : ∀ p : (P ⊓ K : Subgroup G), τ p = π (Subgroup.inclusion inf_le_left p))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (hlog : ∀ p : (P ⊓ K : Subgroup G), logP (Subgroup.inclusion inf_le_left p) = 1)
  (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hπ : Continuous fun x : P × V => π x.1 x.2)

local notation "Sections" => τ.coindV (subgroupInclusionHom inf_le_right)
local notation "A" => coinducedExponentialTwistCompact hτ hPK logP hlog hP hK hπ

include hτ hPK hlog hP hK hπ in
/-- Under modular norm covariance the compact exponential family admits
jointly continuous unitary Hilbert realizations at imaginary parameters. -/
def CoinducedExponentialTwistUnitaryRealizationStatement : Prop :=
  have := ‹BorelSpace P›;
  have := ‹BorelSpace G›;
  have := ‹SecondCountableTopology G›;
  have := ‹LocallyCompactSpace G›;
  ∀ (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (μP : Measure P) [μP.IsHaarMeasure],
  (∀ (p : P) (v : V), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2) →
  ∀ t : Fin d → ℝ,
    ∃ (H : Type (max uG uV)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (β : G →* (H →L[ℂ] H)) (J : Sections →L[ℂ] H),
      IsContinuousRepresentation β ∧
      (∀ g x y, ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      Function.Injective J ∧ DenseRange J ∧
      ∀ g f, J (A (fun i => (t i : ℂ) * Complex.I) g f) = β g (J f)

theorem coinducedExponentialTwistUnitaryRealization :
    CoinducedExponentialTwistUnitaryRealizationStatement logP hτ hPK hlog hP hK hπ := by
  intro μG _ _ μP _ hmod t
  obtain ⟨b, hb, hnorm⟩ := exists_hasCompactSupport_normalizingWeight hP hK hPK μP
  let z : Fin d → ℂ := fun i => (t i : ℂ) * Complex.I
  let πt := coinductionExponentialTwist π logP z
  have hmodt := norm_sq_coinductionExponentialTwist_imaginary π hmod logP t
  have hπt := continuous_coinductionExponentialTwist π logP hπ z
  have hτt (p : (P ⊓ K : Subgroup G)) : τ p = πt (Subgroup.inclusion inf_le_left p) := by
    rw [hτ p]
    apply ContinuousLinearMap.ext
    intro x
    simp [πt, hlog p]
  let form := coinducedInvariantPositiveForm πt b hb μG μP hnorm hmodt
  let β := coinducedHilbertAction πt b hb μG μP hnorm hmodt
  let J := compactCoinducedHilbertEmbedding πt b hb μG μP hnorm hmodt hτt hPK hP hK hπt
  refine ⟨form.HilbertCompletion, inferInstance, inferInstance, inferInstance, β, J,
    isContinuousRepresentation_coinducedHilbertAction πt b hb μG μP hnorm hmodt,
    inner_coinducedHilbertAction πt b hb μG μP hnorm hmodt,
    compactCoinducedHilbertEmbedding_injective πt b hb μG μP hnorm hmodt hτt hPK hP hK hπt,
    compactCoinducedHilbertEmbedding_denseRange πt b hb μG μP hnorm hmodt hτt hPK hP hK hπt, ?_⟩
  intro g f
  exact (coinducedHilbertAction_compactEmbedding πt b hb μG μP hnorm hmodt
    hτt hPK hP hK hπt g f).symm

end Langlands.Archimedean
