import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Shahidi.LeviJacquetInductionStages
import Langlands.Representation.Shahidi.LeviJacquetPairStagePullback

/-! # The Jacquet scalar for moving the first factor past a pair -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory NormalizedIntertwining
  RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier

open private ComputesJacquet swapPredecessors
  from Langlands.Representation.Shahidi.LeviJacquetSwapComposition

set_option maxHeartbeats 900000 in
/-- Choose the nonzero Jacquet form normalized by a specified pair of
Whittaker forms and a rectangular Haar measure. -/
def normalizedTwoBlockLeviJacquetFunctional {m n : ℕ}
    {V W : Type (max uF uV)} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)
    (hπ : IsOfWhittakerType m (standardCharacter ψ m) π)
    (hρ : IsOfWhittakerType n (standardCharacter ψ n) ρ)
    (ℓ : glFunctionals ψ m π) (k : glFunctionals ψ n ρ)
    (hℓ : ℓ.val ≠ 0) (hk : k.val ≠ 0) :
    { J : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n π ρ) //
      J.val ≠ 0 ∧ ComputesJacquet.{uF, uV} F ψ ν m n π ρ ℓ.val k.val J.val } :=
  Classical.indefiniteDescription _
    (exists_twoBlockLeviJacquetFunctional.{uF, max uF uV} F (m := m) (n := n)
      (π₁ := π) (π₂ := ρ) ψ hπ hρ ℓ k hℓ hk ν)

section Composition

variable {V₁ V₂ V₃ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃]
  (π₁ : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) V₂)
  (π₃ : Representation ℂ (GeneralLinear (c + 1) F.Carrier) V₃)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)

local notation "ABC" => TwoBlockInducedCarrier F a (b + 1 + c) π₁ (twoBlockInduced F b c π₂ π₃)
local notation "πAB" => twoBlockInduced F a b π₁ π₂
local notation "πBA" => twoBlockInduced F b a π₂ π₁
local notation "πAC" => twoBlockInduced F a c π₁ π₃
local notation "πCA" => twoBlockInduced F c a π₃ π₁
local notation "πBC" => twoBlockInduced F b c π₂ π₃

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
/-- Construct the intermediate Jacquet forms to compute the scalar for
the successive swaps \(ABC\mapsto BAC\mapsto BCA\). -/
theorem leviJacquetSwapComposition_pullback_of_pairEquations
    (U : (πAB).IntertwiningMap ((πBA).comp
      (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) (swapPredecessors a b)))).toMonoidHom))
    (V : (πAC).IntertwiningMap ((πCA).comp
      (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) (swapPredecessors a c)))).toMonoidHom))
    (h₁ : IsOfWhittakerType a (standardCharacter ψ a) π₁)
    (h₂ : IsOfWhittakerType b (standardCharacter ψ b) π₂)
    (h₃ : IsOfWhittakerType c (standardCharacter ψ c) π₃)
    (ℓ₁ : glFunctionals ψ a π₁) (ℓ₂ : glFunctionals ψ b π₂) (ℓ₃ : glFunctionals ψ c π₃)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0)
    (JBC : glFunctionals ψ (b + 1 + c) πBC)
    (hBC : ComputesJacquet.{uF, uV} F ψ ν b c π₂ π₃ ℓ₂.val ℓ₃.val JBC.val)
    (J₀ : glFunctionals ψ (a + 1 + (b + 1 + c)) (twoBlockInduced F a (b + 1 + c) π₁ πBC))
    (J₅ : glFunctionals ψ (b + 1 + c + 1 + a) (twoBlockInduced F (b + 1 + c) a πBC π₁))
    (hJ₀ : ComputesJacquet.{uF, uV} F ψ ν a (b + 1 + c) π₁ πBC ℓ₁.val JBC.val J₀.val)
    (hJ₅ : ComputesJacquet.{uF, uV} F ψ ν (b + 1 + c) a πBC π₁ JBC.val ℓ₁.val J₅.val)
    (d₁ d₂ : ℂ)
    (hU : ∀ (J : TwoBlockInducedCarrier F a b π₁ π₂ →ₗ[ℂ] ℂ)
      (J' : TwoBlockInducedCarrier F b a π₂ π₁ →ₗ[ℂ] ℂ),
        ComputesJacquet.{uF, uV} F ψ ν a b π₁ π₂ ℓ₁.val ℓ₂.val J →
        ComputesJacquet.{uF, uV} F ψ ν b a π₂ π₁ ℓ₂.val ℓ₁.val J' →
        ∀ x : TwoBlockInducedCarrier F a b π₁ π₂, J' (U x) = d₁ * J x)
    (hV : ∀ (J : TwoBlockInducedCarrier F a c π₁ π₃ →ₗ[ℂ] ℂ)
      (J' : TwoBlockInducedCarrier F c a π₃ π₁ →ₗ[ℂ] ℂ),
        ComputesJacquet.{uF, uV} F ψ ν a c π₁ π₃ ℓ₁.val ℓ₃.val J →
        ComputesJacquet.{uF, uV} F ψ ν c a π₃ π₁ ℓ₃.val ℓ₁.val J' →
        ∀ x : TwoBlockInducedCarrier F a c π₁ π₃, J' (V x) = d₂ * J x)
    (f : ABC) :
    J₅.val (leviJacquetSwapComposition.{uF, uV} F (a := a) (b := b) (c := c)
      (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) π₁ π₂ π₃
      (by with_reducible_and_instances exact U)
      (by with_reducible_and_instances exact V) h₁.1.1 h₂.1.1 h₃.1.1 f) =
      (d₁ * d₂) * J₀.val f := by
  with_reducible_and_instances
    let JAB := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := a) (n := b) π₁ π₂
      ψ ν h₁ h₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂
    let JBA := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := b) (n := a) π₂ π₁
      ψ ν h₂ h₁ ℓ₂ ℓ₁ hℓ₂ hℓ₁
    let JAC := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := a) (n := c) π₁ π₃
      ψ ν h₁ h₃ ℓ₁ ℓ₃ hℓ₁ hℓ₃
    let JCA := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := c) (n := a) π₃ π₁
      ψ ν h₃ h₁ ℓ₃ ℓ₁ hℓ₃ hℓ₁
    have hABtype :=
      twoBlockInduced_isOfWhittakerType.{uF, max uF uV} F (π₁ := π₁) (π₂ := π₂) ψ h₁ h₂
    have hBAtype :=
      twoBlockInduced_isOfWhittakerType.{uF, max uF uV} F (π₁ := π₂) (π₂ := π₁) ψ h₂ h₁
    have hACtype :=
      twoBlockInduced_isOfWhittakerType.{uF, max uF uV} F (π₁ := π₁) (π₂ := π₃) ψ h₁ h₃
    have hCAtype :=
      twoBlockInduced_isOfWhittakerType.{uF, max uF uV} F (π₁ := π₃) (π₂ := π₁) ψ h₃ h₁
    let J₁ := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := a + 1 + b) (n := c) πAB π₃
      ψ ν hABtype h₃ JAB.val ℓ₃ JAB.property.1 hℓ₃
    let J₂ := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := b + 1 + a) (n := c) πBA π₃
      ψ ν hBAtype h₃ JBA.val ℓ₃ JBA.property.1 hℓ₃
    let J₃ := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := b) (n := a + 1 + c) π₂ πAC
      ψ ν h₂ hACtype ℓ₂ JAC.val hℓ₂ JAC.property.1
    let J₄ := normalizedTwoBlockLeviJacquetFunctional.{uF, uV} F (m := b) (n := c + 1 + a) π₂ πCA
      ψ ν h₂ hCAtype ℓ₂ JCA.val hℓ₂ JCA.property.1
    exact leviJacquetSwapComposition_pullback.{uF, uV} F (a := a) (b := b) (c := c)
      (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) π₁ π₂ π₃ U V ψ ν
      h₁ h₂ h₃ ℓ₁ ℓ₂ ℓ₃ hℓ₁ hℓ₂ hℓ₃
      JAB.val JBA.val JAC.val JCA.val JBC JAB.property.2 JBA.property.2 JAC.property.2 JCA.property.2 hBC
      J₀ J₁.val J₂.val J₃.val J₄.val J₅ hJ₀ J₁.property.2 J₂.property.2 J₃.property.2 J₄.property.2 hJ₅ d₁ d₂
      (hU JAB.val.val JBA.val.val JAB.property.2 JBA.property.2)
      (hV JAC.val.val JCA.val.val JAC.property.2 JCA.property.2) f

end Composition

section PairSlots

variable {m n : ℕ} {V₁ V₂ W₁ W₂ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  (ρ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (ρ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (τ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁)
  (τ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂)

private abbrev pairMapZero
    (f : (pairFamily ρ₁ ρ₂ 0).IntertwiningMap (pairFamily τ₁ τ₂ 0)) :
    ρ₁.IntertwiningMap τ₁ := f

private abbrev pairMapOne
    (f : (pairFamily ρ₁ ρ₂ 1).IntertwiningMap (pairFamily τ₁ τ₂ 1)) :
    ρ₂.IntertwiningMap τ₂ := f

end PairSlots

section Stages

variable
  (σ₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + 1) F.Carrier))
  (σ₂ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (b + 1) F.Carrier))
  (σ₃ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (c + 1) F.Carrier))
  (s₁ s₂ s₃ : ℂ)

local notation "π₁[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (a + 1) t) σ₁.representation
local notation "π₂[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (b + 1) t) σ₂.representation
local notation "π₃[" t "]" =>
  twist (PadicField.TopologicalData.determinantComplexPower T (c + 1) t) σ₃.representation

private abbrev castRank {m n : ℕ} (h : m = n) :=
  (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) h))).toMonoidHom

set_option maxHeartbeats 4000000 in
/-- The first adjacent intertwiner on the ordered product of the two twisted
factors. -/
def firstPairStagesOrderedMap
    (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃) :
    (twoBlockInduced F a b π₁[s₁] π₂[s₂]).IntertwiningMap
      ((twoBlockInduced F b a π₂[s₂] π₁[s₁]).comp (castRank F (swapPredecessors a b))) := by
  let u := firstPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U 0
  exact pairMapZero.{uF, uV} F (m := a + 1 + b) (n := c)
    (twoBlockInduced F a b π₁[s₁] π₂[s₂]) π₃[s₃]
    ((twoBlockInduced F b a π₂[s₂] π₁[s₁]).comp (castRank F (swapPredecessors a b)))
    ((π₃[s₃]).comp (castRank F (rfl : c = c))) u

set_option maxHeartbeats 4000000 in
/-- The last adjacent intertwiner on the ordered product of the two twisted
factors. -/
def lastPairStagesOrderedMap
    (V : LastPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃) :
    (twoBlockInduced F b c π₂[s₂] π₃[s₃]).IntertwiningMap
      ((twoBlockInduced F c b π₃[s₃] π₂[s₂]).comp (castRank F (swapPredecessors b c))) := by
  let v := lastPairStagesInducingMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ V 1
  exact pairMapOne.{uF, uV} F (m := a) (n := b + 1 + c)
    π₁[s₁] (twoBlockInduced F b c π₂[s₂] π₃[s₃])
    ((π₁[s₁]).comp (castRank F (rfl : a = a)))
    ((twoBlockInduced F c b π₃[s₃] π₂[s₂]).comp (castRank F (swapPredecessors b c))) v

set_option maxHeartbeats 1000000 in
/-- The first-past-pair map in the ordered products, formed from the
first adjacent map on \(ABC\) and the last adjacent map on \(BAC\). -/
def firstPastPairStagesJacquetMap
    (U : FirstPairStagesMaps.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃)
    (V : LastPairStagesMaps.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃)
    (h₁ : IsSmooth π₁[s₁]) (h₂ : IsSmooth π₂[s₂]) (h₃ : IsSmooth π₃[s₃]) :=
  leviJacquetSwapComposition.{uF, uV} F (a := a) (b := b) (c := c)
    (V₁ := σ₁) (V₂ := σ₂) (V₃ := σ₃) π₁[s₁] π₂[s₂] π₃[s₃]
    (by with_reducible_and_instances exact
      firstPairStagesOrderedMap.{uF, uV} F σ₁ σ₂ σ₃ s₁ s₂ s₃ U)
    (by with_reducible_and_instances exact
      lastPairStagesOrderedMap.{uF, uV} F σ₂ σ₁ σ₃ s₂ s₁ s₃ V) h₁ h₂ h₃

end Stages

end Langlands.Shahidi
