import Langlands.Representation.Shahidi.LeviJacquetStabilizationProof
import Langlands.Representation.RankinSelberg.NormalizedProductWhittakerTypeProof

/-! # Levi Jacquet functionals for induction in stages

Two-block normalized induction of representations of Whittaker type
has a Whittaker functional normalized by the open-cell integral. The
Levi stabilization identifies that functional on every section, which
allows the inducing blocks themselves to be induced representations. -/

noncomputable section

open MeasureTheory

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {m n : ℕ}
variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
variable {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
variable {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
variable (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)

/-- The two-block realization used in the Jacquet integrals is of Whittaker
type when the inducing representations are of Whittaker type. -/
theorem twoBlockInduced_isOfWhittakerType
    (h₁ : letI := F.canonicalTopologicalData.topology;
      IsOfWhittakerType m (standardCharacter ψ m) π₁)
    (h₂ : letI := F.canonicalTopologicalData.topology;
      IsOfWhittakerType n (standardCharacter ψ n) π₂) :
    letI := F.canonicalTopologicalData.topology
    IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n π₁ π₂) := by
  let := F.canonicalTopologicalData.topology
  have hshape (r : ℕ) (D : BlockShape (r + 1)) (d : Fin D.length → ℕ)
      (hd : ∀ i, D.size i = d i + 1)
      {V : Fin D.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (σ : ∀ i, Representation ℂ (GeneralLinear (D.size i) F.Carrier) (V i))
      (hσ : ∀ i, IsOfWhittakerType (d i) (standardCharacter ψ (d i)) (hd i ▸ σ i)) :
      IsOfWhittakerType r (standardCharacter ψ r) (F.canonicalNormalizedProductInduced D σ) := by
    cases D with
    | mk k size hpos hsum =>
      dsimp only at d hd V σ hσ ⊢
      have hs : size = fun i => d i + 1 := funext hd
      subst size
      exact normalizedProductWhittakerType p F ψ r k d hsum σ hσ
  let d : Fin 2 → ℕ := ![m, n]
  have hd (i : Fin 2) : (twoBlockShape m n).size i = d i + 1 := by
    fin_cases i <;> rfl
  apply hshape (m + 1 + n) (twoBlockShape m n) d hd (V := pairCarrier V₁ V₂) (pairFamily π₁ π₂)
  intro i
  fin_cases i
  · exact h₁
  · exact h₂

set_option maxHeartbeats 800000 in
/-- The open-cell normalization gives a nonzero Levi-stabilized Jacquet
functional on the two-block product of any two representations of Whittaker
type. -/
theorem exists_twoBlockLeviJacquetFunctional
    (h₁ : letI := F.canonicalTopologicalData.topology;
      IsOfWhittakerType m (standardCharacter ψ m) π₁)
    (h₂ : letI := F.canonicalTopologicalData.topology;
      IsOfWhittakerType n (standardCharacter ψ n) π₂)
    (ℓ₁ : letI := F.canonicalTopologicalData.topology; glFunctionals ψ m π₁)
    (ℓ₂ : letI := F.canonicalTopologicalData.topology; glFunctionals ψ n π₂)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0)
    (ν : letI := F.canonicalTopologicalData.topology; letI := borel F.Carrier;
      AdditiveHaarMeasure F.Carrier) :
    let T := F.canonicalTopologicalData
    letI := T.topology
    letI := borel F.Carrier
    ∃ J : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n π₁ π₂),
      J.val ≠ 0 ∧ ∀ f, HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁.val ℓ₂.val)
        (rectangularMeasure ν (n + 1) (m + 1)) (twoBlockEval F m n π₁ π₂ f) (J.val f) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.secondCountableTopology
  let := T.sigmaCompactSpace
  let := T.fieldT2
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  dsimp only
  let μ := rectangularMeasure ν (n + 1) (m + 1)
  obtain ⟨J, hJ⟩ := twoBlockJacquetFunctionalExtension p F m n π₁ π₂ ψ
    ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property μ
  refine ⟨J, twoBlockJacquetStabilizes_of_agreesWithCell F m n π₁ π₂ ψ ℓ₁.val ℓ₂.val
    h₁.1.1 h₂.1.1 ℓ₁.property ℓ₂.property hℓ₁ hℓ₂ μ J hJ ?_⟩
  exact fun hJ₀ L => (twoBlockInduced_isOfWhittakerType F ψ h₁ h₂).eq_smul hJ₀ L

end Langlands.Shahidi
