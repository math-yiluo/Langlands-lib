import Langlands.BaseChange.TwistedCharacterRegularValues
import Langlands.JacquetLanglands.TransferInputs.DivisionCharacterLocalization
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceSquareIntegrability

/-! # Two-place character identities from matching tests -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.BaseChange (IsEllipticSupported ordinaryRegularSemisimpleCharacterValues_charZero)
open Classification HarmonicAnalysis MeasureTheory

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]
  {F₂ : Type} [Field F₂] [ValuativeRel F₂] [TopologicalSpace F₂]
  [IsNonarchimedeanLocalField F₂] [CharZero F₂]
  {D₂ : Type} [DivisionRing D₂] [Algebra F₂ D₂] [FiniteDimensional F₂ D₂]
  [Algebra.IsCentral F₂ D₂] [TopologicalSpace D₂] [IsModuleTopology F₂ D₂]

/-- A finite trace identity on matching local tests yields the two-place character identity
when the split representations are generic with unitary central characters. -/
theorem hasTwoPlaceCharacterIdentity_of_matching_trace_sum
    (htransfer₁ : DivisionRegularTransferStatement.{u})
    (htransfer₂ : DivisionRegularTransferStatement.{0})
    (hintegral₁ : DivisionMatchingIntegralStatement.{u})
    (hintegral₂ : DivisionMatchingIntegralStatement.{0})
    {r : ℕ} (hn₁ : Module.finrank F D = (r + 1) ^ 2)
    (hn₂ : Module.finrank F₂ D₂ = (r + 1) ^ 2)
    (π₁ : SmoothRep.{0, u, uV} ℂ (GeneralLinear (r + 1) F))
    (π₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F₂))
    (ψ₁ : UnitaryAdditiveCharacter F) (ψ₂ : UnitaryAdditiveCharacter F₂)
    (hπ₁ : Whittaker.IsGeneric ψ₁ r π₁.representation)
    (hπ₂ : Whittaker.IsGeneric ψ₂ r π₂.representation)
    (ω₁ : UnitaryCentralCharacter π₁.representation)
    (ω₂ : UnitaryCentralCharacter π₂.representation)
    {I : Type} [Fintype I]
    (τ : I → SmoothRep.{0, u, uW} ℂ Dˣ) (σ : I → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
    [∀ i, FiniteDimensional ℂ (τ i)] [∀ i, FiniteDimensional ℂ (σ i)]
    (hτ : ∀ i, IsAdmissible (τ i).representation)
    (hσ : ∀ i, IsAdmissible (σ i).representation)
    (hτirr : ∀ i, (τ i).representation.IsIrreducible)
    (hσirr : ∀ i, (σ i).representation.IsIrreducible)
    (m : I → ℕ) (hm : ∀ i, 0 < m i)
    (i₀ : I) (B : SmoothRep.{0, u, uW} ℂ Dˣ)
    (hB : Nonempty ((τ i₀).representation.Equiv B.representation))
    (htriv : Nonempty ((σ i₀).representation.Equiv (Representation.trivial ℂ D₂ˣ ℂ))) :
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    letI : BorelSpace Dˣ := ⟨rfl⟩
    letI : MeasurableSpace D₂ˣ := borel _
    letI : BorelSpace D₂ˣ := ⟨rfl⟩
    letI := JacquetLanglands.isTopologicalRing F D
    letI := JacquetLanglands.isTopologicalRing F₂ D₂
    letI := generalLinear_t2Space F (r + 1)
    letI := generalLinear_locallyCompactSpace F (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F (r + 1)
    letI := units_isTopologicalGroup F D
    letI := units_t2Space F D
    letI := units_locallyCompactSpace F D
    letI := units_totallyDisconnectedSpace F D
    letI := generalLinear_t2Space F₂ (r + 1)
    letI := generalLinear_locallyCompactSpace F₂ (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
    letI := units_isTopologicalGroup F₂ D₂
    letI := units_t2Space F₂ D₂
    letI := units_locallyCompactSpace F₂ D₂
    letI := units_totallyDisconnectedSpace F₂ D₂
    ∀ (μ₁ : Measure (GeneralLinear (r + 1) F)) [μ₁.IsHaarMeasure]
      (μ₁' : Measure Dˣ) [μ₁'.IsHaarMeasure]
      (μ₂ : Measure (GeneralLinear (r + 1) F₂)) [μ₂.IsHaarMeasure]
      (μ₂' : Measure D₂ˣ) [μ₂'.IsHaarMeasure],
      (∀ (f₁ : SchwartzBruhat (GeneralLinear (r + 1) F)) (f₁' : SchwartzBruhat Dˣ)
        (f₂ : SchwartzBruhat (GeneralLinear (r + 1) F₂)) (f₂' : SchwartzBruhat D₂ˣ),
        IsEllipticSupported (f₁ : GeneralLinear (r + 1) F → ℂ) →
        IsDivisionRegularSupported F D (f₁' : Dˣ → ℂ) →
        AreMatching μ₁ μ₁' (f₁ : GeneralLinear (r + 1) F → ℂ) (f₁' : Dˣ → ℂ) →
        IsEllipticSupported (f₂ : GeneralLinear (r + 1) F₂ → ℂ) →
        IsDivisionRegularSupported F₂ D₂ (f₂' : D₂ˣ → ℂ) →
        AreMatching μ₂ μ₂' (f₂ : GeneralLinear (r + 1) F₂ → ℂ) (f₂' : D₂ˣ → ℂ) →
        Character.distribution μ₁ π₁.representation hπ₁.2.1 f₁ *
            Character.distribution μ₂ π₂.representation hπ₂.2.1 f₂ =
          ∑ i, Character.distribution μ₁' (τ i).representation (hτ i) f₁' *
            ((m i : ℂ) * Character.distribution μ₂' (σ i).representation (hσ i) f₂')) →
      HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) (r + 1) B := by
  let : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  let : MeasurableSpace D₂ˣ := borel _
  have : BorelSpace D₂ˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F D
  have := JacquetLanglands.isTopologicalRing F₂ D₂
  have := generalLinear_t2Space F (r + 1)
  have := generalLinear_locallyCompactSpace F (r + 1)
  have := generalLinear_totallyDisconnectedSpace F (r + 1)
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space F₂ (r + 1)
  have := generalLinear_locallyCompactSpace F₂ (r + 1)
  have := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  intro μ₁ _ μ₁' _ μ₂ _ μ₂' _ htraces
  apply hasTwoPlaceCharacterIdentity_of_generic_finite_family hn₁ hn₂ π₁ π₂ ψ₁ ψ₂ hπ₁ hπ₂
    ω₁ ω₂ τ σ hτ hσ hτirr hσirr m hm i₀ B hB htriv
  intro x x' y y' hx hy
  obtain ⟨a, ha⟩ :=
    ordinaryRegularSemisimpleCharacterValues_charZero F (r + 1) π₁.representation hπ₁.2.1
      hπ₁.1 x hx.1.1
  obtain ⟨b, hb⟩ :=
    ordinaryRegularSemisimpleCharacterValues_charZero F₂ (r + 1) π₂.representation hπ₂.2.1
      hπ₂.1 y hy.1.1
  let c (i : I) := LinearMap.trace ℂ (τ i) ((τ i).representation x')
  let d (i : I) := LinearMap.trace ℂ (σ i) ((σ i).representation y')
  have hc (i : I) : HasCharacterValue (τ i).representation (hτ i) x' (c i) :=
    hasCharacterValue_trace (τ i).representation (hτ i) x'
  have hd (i : I) : HasCharacterValue (σ i).representation (hσ i) y' (d i) :=
    hasCharacterValue_trace (σ i).representation (hσ i) y'
  obtain ⟨f₁, f₁', hf₁, hf₁', hmatch₁, haEval, hcEval⟩ :=
    exists_matching_tests_for_character_values htransfer₁ hintegral₁ hn₁ hx π₁
      hπ₁.2.1 τ hτ ha hc μ₁ μ₁'
  obtain ⟨f₂, f₂', hf₂, hf₂', hmatch₂, hbEval, hdEval⟩ :=
    exists_matching_tests_for_character_values htransfer₂ hintegral₂ hn₂ hy π₂
      hπ₂.2.1 σ hσ hb hd μ₂ μ₂'
  refine ⟨a, b, c, d, ha, hb, hc, hd, ?_⟩
  simpa only [haEval, hbEval, hcEval, hdEval] using
    htraces f₁ f₁' f₂ f₂' hf₁ hf₁' hmatch₁ hf₂ hf₂' hmatch₂

end Langlands.JacquetLanglands
