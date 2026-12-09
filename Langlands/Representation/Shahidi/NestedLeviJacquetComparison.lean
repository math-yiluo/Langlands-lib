import Langlands.Representation.Shahidi.NestedLeviJacquetTest
import Langlands.Representation.Whittaker.Transport

/-!
# Comparing normalized nested Jacquet functionals

The measure-preserving change of coordinates identifies the normalized
functionals once the scalar evaluations in the two bracketings are
identified on the corresponding open-cell points.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

section RankCast

variable {K : Type uF} [Field K] [TopologicalSpace K]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {m n : ℕ}

/-- Entry-preserving transport of the total rank transports the Whittaker
functional with its standard character. -/
def glFunctional_rankCast (ψ : UnitaryAdditiveCharacter K)
    (h : m + 1 = n + 1) {ρ : Representation ℂ (GeneralLinear (n + 1) K) V}
    (J : glFunctionals ψ n ρ) :
    glFunctionals ψ m (ρ.comp (GeneralLinear.reindex (R := K) (finCongr h)).toMonoidHom) :=
  ⟨J.val, by
    obtain rfl : m = n := Nat.add_right_cancel h
    rw [reindex_finCongr_rfl]
    change J.val ∈ glFunctionals ψ m (ρ.comp (MonoidHom.id _))
    rw [MonoidHom.comp_id]
    exact J.property⟩

end RankCast

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local instance nestedComparisonTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance nestedComparisonValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance nestedComparisonLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance nestedComparisonT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance nestedComparisonSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance nestedComparisonSigmaCompact : SigmaCompactSpace F.Carrier :=
  F.canonicalTopologicalData.sigmaCompactSpace
local instance nestedComparisonMeasurableSpace : MeasurableSpace F.Carrier := borel _
local instance nestedComparisonBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩

variable {V₁ V₂ V₃ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃]
variable (π₁ : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) V₂)
  (π₃ : Representation ℂ (GeneralLinear (c + 1) F.Carrier) V₃)
variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (ℓ₃ : V₃ →ₗ[ℂ] ℂ)

local notation "π₁₂" => twoBlockInduced F a b π₁ π₂
local notation "π₂₃" => twoBlockInduced F b c π₂ π₃
local notation "πL" => twoBlockInduced F (a + 1 + b) c π₁₂ π₃
local notation "πR" => twoBlockInduced F a (b + 1 + c) π₁ π₂₃
local notation "rL" => a + 1 + b + 1 + c
local notation "rR" => a + 1 + (b + 1 + c)

private abbrev totalRankAssoc (a b c : ℕ) :
    (a + 1 + b + 1 + c) + 1 = (a + 1 + (b + 1 + c)) + 1 :=
  Nat.add_assoc (a + 1) (b + 1) (c + 1)

set_option maxHeartbeats 1500000 in
/-- Equality of the scalar cell integrands under the coordinate change
identifies the normalized Levi-stabilized functionals under regrouping. -/
theorem nestedLeviJacquetFunctional_eq_of_integrands
    (hπ₁ : IsOfWhittakerType a (standardCharacter ψ a) π₁)
    (hπ₂ : IsOfWhittakerType b (standardCharacter ψ b) π₂)
    (hπ₃ : IsOfWhittakerType c (standardCharacter ψ c) π₃)
    (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (hℓ₃ : ℓ₃ ≠ 0)
    (J₁₂ : TwoBlockInducedCarrier F a b π₁ π₂ →ₗ[ℂ] ℂ)
    (J₂₃ : TwoBlockInducedCarrier F b c π₂ π₃ →ₗ[ℂ] ℂ)
    (JL : glFunctionals ψ rL πL) (JR : glFunctionals ψ rR πR)
    (h₁₂ : ∀ f, HasLeviJacquetIntegral a b ψ (pairFunctional ℓ₁ ℓ₂)
      (rectangularMeasure ν (b + 1) (a + 1)) (twoBlockEval F a b π₁ π₂ f) (J₁₂ f))
    (h₂₃ : ∀ f, HasLeviJacquetIntegral b c ψ (pairFunctional ℓ₂ ℓ₃)
      (rectangularMeasure ν (c + 1) (b + 1)) (twoBlockEval F b c π₂ π₃ f) (J₂₃ f))
    (hL : ∀ f, HasLeviJacquetIntegral (a + 1 + b) c ψ (pairFunctional J₁₂ ℓ₃)
      (rectangularMeasure ν (c + 1) ((a + 1) + (b + 1)))
      (twoBlockEval F (a + 1 + b) c π₁₂ π₃ f) (JL.val f))
    (hR : ∀ f, HasLeviJacquetIntegral a (b + 1 + c) ψ (pairFunctional ℓ₁ J₂₃)
      (rectangularMeasure ν ((b + 1) + (c + 1)) (a + 1))
      (twoBlockEval F a (b + 1 + c) π₁ π₂₃ f) (JR.val f))
    (E : Representation.Equiv πL ((πR).comp
      (GeneralLinear.reindex (R := F.Carrier) (finCongr (totalRankAssoc a b c))).toMonoidHom))
    (he : ∀ f Y Z,
      let xz := threeBlockJacquetChange (a := a + 1) (b := b + 1) (c := c + 1) (Y, Z)
      leftNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ f Y Z =
        rightNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ (E f) xz.2 xz.1) :
    JL.val = JR.val.comp E.toLinearEquiv.toLinearMap := by
  have hsm₁ : IsSmooth π₁ := hπ₁.1.1
  have hsm₂ : IsSmooth π₂ := hπ₂.1.1
  have hsm₃ : IsSmooth π₃ := hπ₃.1.1
  have htest := exists_leftNestedJacquetIntegrand_integral_one.{uF, uV}
    F (a := a) (b := b) (c := c) π₁ π₂ π₃ ψ ν ℓ₁ ℓ₂ ℓ₃ hsm₁ hsm₂ hsm₃ hℓ₁ hℓ₂ hℓ₃
  obtain ⟨f, hf, hone⟩ := htest
  let μL := (rectangularMeasure ν (c + 1) ((a + 1) + (b + 1))).prod
    (rectangularMeasure ν (b + 1) (a + 1))
  let μR := (rectangularMeasure ν ((b + 1) + (c + 1)) (a + 1)).prod
    (rectangularMeasure ν (c + 1) (b + 1))
  let e := (threeBlockJacquetChange (F := F.Carrier) (a := a + 1) (b := b + 1)
    (c := c + 1)).trans MeasurableEquiv.prodComm
  have hpres : MeasurePreserving e μL μR :=
    Measure.measurePreserving_swap.comp (measurePreserving_threeBlockJacquetChange ν)
  let φL := fun yz : _ × _ =>
    leftNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ f yz.1 yz.2
  let φR := fun zx : _ × _ =>
    rightNestedJacquetIntegrand.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ (E f) zx.1 zx.2
  have hφ : φL = φR ∘ e := funext fun yz => he f yz.1 yz.2
  have hRint : Integrable φR μR := (hpres.integrable_comp_emb e.measurableEmbedding).mp (hφ ▸ hf)
  have hLval : JL.val f = ∫ yz, φL yz ∂μL :=
    iterated_leviStableIntegral_eq_integral F hf
      (leftNestedJacquetIntegrand_stabilizes.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ ν J₁₂ h₁₂ f)
      (hL f)
  have hRval : JR.val (E f) = ∫ zx, φR zx ∂μR :=
    iterated_leviStableIntegral_eq_integral F hRint
      (rightNestedJacquetIntegrand_stabilizes.{uF, uV} F π₁ π₂ π₃ ψ ℓ₁ ℓ₂ ℓ₃ ν J₂₃ h₂₃ (E f))
      (hR (E f))
  have hEq : JR.val (E f) = JL.val f :=
    hRval.trans ((hpres.integral_comp' φR).symm.trans
      ((congrArg (fun φ => ∫ yz, φ yz ∂μL) hφ).symm.trans hLval.symm))
  have htest_value : JL.val f = 1 := hLval.trans hone
  have hJL₀ : JL.val ≠ 0 := by
    intro hz
    have hz' : JL.val f = 0 := LinearMap.congr_fun hz f
    exact zero_ne_one (hz'.symm.trans htest_value)
  let L : glFunctionals ψ rL πL :=
    functionalsComap E.toIntertwiningMap (glFunctional_rankCast ψ (totalRankAssoc a b c) JR)
  have htype : IsOfWhittakerType rL (standardCharacter ψ rL) πL :=
    twoBlockInduced_isOfWhittakerType F (m := a + 1 + b) (n := c) (π₁ := π₁₂) (π₂ := π₃) ψ
      (twoBlockInduced_isOfWhittakerType F (m := a) (n := b) (π₁ := π₁) (π₂ := π₂) ψ hπ₁ hπ₂) hπ₃
  have hline : ∃ d : ℂ, L = d • JL :=
    IsOfWhittakerType.eq_smul (F := F.Carrier) (n := rL) (θ := standardCharacter ψ rL)
      (π := πL) htype (ℓ₀ := JL) hJL₀ L
  obtain ⟨d, hd⟩ := hline
  have hd' : d = 1 := by
    have hdf := congrArg (fun z : glFunctionals ψ rL πL => z.val f) hd
    change JR.val (E f) = d * JL.val f at hdf
    calc
      d = d * 1 := (mul_one d).symm
      _ = d * JL.val f := congrArg (d * ·) htest_value.symm
      _ = JR.val (E f) := hdf.symm
      _ = 1 := hEq.trans htest_value
  have hl : L = JL := hd.trans ((congrArg (· • JL) hd').trans (one_smul ℂ JL))
  exact (congrArg (fun z : glFunctionals ψ rL πL => z.val) hl).symm

end Langlands.Shahidi
