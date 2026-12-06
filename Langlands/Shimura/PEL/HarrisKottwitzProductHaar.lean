import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Langlands.Shimura.PEL.HarrisKottwitzQuotient

/-! # Product Haar measure on the Harris split-centre quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField _root_.Algebra MeasureTheory Set Topology
open Langlands.Global Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzGlobal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

include C in
/-- The split-centre quotient is locally compact by its norm-one adelic realization. -/
theorem quotientPoints_locallyCompactSpace : LocallyCompactSpace (QuotientPoints σ) :=
  (normOneAdelicEquiv D C).toHomeomorph.locallyCompactSpace_iff.mp inferInstance

include C in
/-- The split-centre quotient is Polish by its norm-one adelic realization. -/
theorem quotientPoints_polishSpace : PolishSpace (QuotientPoints σ) :=
  (normOneAdelicEquiv D C).toHomeomorph.symm.isClosedEmbedding.polishSpace

include C in
/-- In the division-algebra case the product Haar measure is right invariant and can be
normalized by the given real Haar measure and the compact open finite level. -/
def productHaarMeasure (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (J : Subgroup Gf)
    (hOpen : IsOpen (J : Set Gf)) (hCompact : IsCompact (J : Set Gf)) :
    {μH : Measure (QuotientPoints σ) // IsProductHaar σ μ₁ J μH} := by
  let : LocallyCompactSpace (QuotientPoints σ) := quotientPoints_locallyCompactSpace D C
  let : PolishSpace (QuotientPoints σ) := quotientPoints_polishSpace D C
  let : LocallyCompactSpace (G₁ × Gf) := inferInstanceAs (LocallyCompactSpace (QuotientPoints σ))
  let : SecondCountableTopology (G₁ × Gf) :=
    inferInstanceAs (SecondCountableTopology (QuotientPoints σ))
  let : T2Space (G₁ × Gf) := inferInstanceAs (T2Space (QuotientPoints σ))
  let : T2Space G₁ := (isEmbedding_prodMkLeft (X := G₁) (1 : Gf)).t2Space
  have hEmbed : IsClosedEmbedding (Prod.mk (1 : G₁) : Gf → G₁ × Gf) := by
    refine ⟨isEmbedding_prodMkRight _, ?_⟩
    rw [show range (Prod.mk (1 : G₁) : Gf → G₁ × Gf) =
        Prod.fst ⁻¹' ({1} : Set G₁) by ext ⟨x, y⟩; simp [eq_comm]]
    exact isClosed_singleton.preimage continuous_fst
  let : LocallyCompactSpace Gf := hEmbed.locallyCompactSpace
  let : SecondCountableTopology Gf := hEmbed.isEmbedding.secondCountableTopology
  let : MeasurableSpace Gf := borel Gf
  let : BorelSpace Gf := ⟨rfl⟩
  let Jc : TopologicalSpace.PositiveCompacts Gf :=
    ⟨⟨J, hCompact⟩, hOpen.interior_eq.symm ▸ ⟨1, J.one_mem⟩⟩
  let μf := Measure.haarMeasure Jc
  let e : G₁ × Gf ≃ₜ* QuotientPoints σ :=
    ⟨MulEquiv.refl _, continuous_id, continuous_id⟩
  let μH : Measure (QuotientPoints σ) := (μ₁.prod μf).map e
  let : μH.IsHaarMeasure := e.isHaarMeasure_map (μ₁.prod μf)
  let : (Measure.haar : Measure (QuotientPoints σ)).IsMulRightInvariant :=
    compactDiscreteQuotientHaarRightInvariant _ (rationalSubgroup σ)
      (isDiscrete_rationalSubgroup D C) (compactSpace_rationalQuotient D C hdiv)
  refine ⟨μH, inferInstance, ?_, ?_⟩
  · rw [Measure.isMulLeftInvariant_eq_smul μH (Measure.haar : Measure (QuotientPoints σ))]
    infer_instance
  · intro B hB
    have hMeas : @MeasurableSet (QuotientPoints σ) _ (B ×ˢ (J : Set Gf)) :=
      (hB.preimage (show Continuous (fun x : QuotientPoints σ => x.1) from
        continuous_fst).measurable).inter
        (hOpen.measurableSet.preimage
          (show Continuous (fun x : QuotientPoints σ => x.2) from continuous_snd).measurable)
    calc
      μH (B ×ˢ (J : Set Gf)) = (μ₁.prod μf) (B ×ˢ (J : Set Gf)) :=
        Measure.map_apply (show Measurable e from e.continuous.measurable) hMeas
      _ = μ₁ B * μf Jc := Measure.prod_prod (μ := μ₁) (ν := μf) B (J : Set Gf)
      _ = μ₁ B := by rw [Measure.haarMeasure_self, mul_one]

end Langlands.Shimura.KottwitzGlobal
