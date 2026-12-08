import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiSource
import Langlands.Representation.NormalizedIntertwining.SegmentCenterShift
import Langlands.Representation.NormalizedIntertwining.UnnormalizedPositiveRank
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof
import Langlands.Representation.Classification.SegmentSocleDerivativesProof

/-! # The unnormalized rational intertwiner in the Shahidi models -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg NormalizedIntertwining
open Classification

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance glTopologicalGroup (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T).generalLinearTopologicalGroup d

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear a F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear b F.Carrier))

local notation "D" => twoBlocks a b ha hb
local notation "π" => twoBlockFactors ha hb A B
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
local notation "ρ" => pairRepresentation ha hb A.representation B.representation

private def pairTwist (s : ℂ) : (D).Levi F.Carrier →* ℂˣ :=
  ((T).determinantComplexPower a (s / 2)).comp (Pi.evalMonoidHom _ 0) *
  ((T).determinantComplexPower b (-(s / 2))).comp (Pi.evalMonoidHom _ 1)

private theorem pairTwist_isOpen_ker (s : ℂ) :
    IsOpen ((pairTwist (F := F) ha hb s).ker : Set ((D).Levi F.Carrier)) := by
  refine isOpen_ker_mul_of_isOpen ?_ ?_
  · change IsOpen ((fun x : (D).Levi F.Carrier => x 0) ⁻¹'
      (((T).determinantComplexPower a (s / 2)).ker : Set (GeneralLinear a F.Carrier)))
    exact ((T).isOpen_ker_determinantComplexPower a (s / 2)).preimage
      (continuous_apply (A := fun i : Fin (D).length => GeneralLinear ((D).size i) F.Carrier) 0)
  · change IsOpen ((fun x : (D).Levi F.Carrier => x 1) ⁻¹'
      (((T).determinantComplexPower b (-(s / 2))).ker : Set (GeneralLinear b F.Carrier)))
    exact ((T).isOpen_ker_determinantComplexPower b (-(s / 2))).preimage
      (continuous_apply (A := fun i : Fin (D).length => GeneralLinear ((D).size i) F.Carrier) 1)

private theorem twistedPair_eq_pairTwist (s : ℂ) :
    (D).blockTensor ((T).shahidiTwistedPair s A.representation B.representation) =
      twist (pairTwist (F := F) ha hb s) ρ := by
  ext1 g
  exact blockTensor_pairFamily_twist ha hb _ _ A.representation B.representation g

set_option maxHeartbeats 850000 in
private def balancedInducingMap (s : ℂ) :
    Representation.IntertwiningMap
      (embeddedInducing T D π (balancedTwoBlockParameter s)).representation
      ((twist (pairTwist (F := F) ha hb s) ρ).comp ((D).leviEquiv F.Carrier).symm.toMonoidHom) where
  toLinearMap := (balancedShahidiSourceTensorEquiv T ha hb A B s).toLinearMap
  isIntertwining' x := by
    let h : ∀ i, (twistedBlocks T D π (balancedTwoBlockParameter s) i).representation.Equiv
        ((T).shahidiTwistedPair s A.representation B.representation i) :=
      Fin.cases (Representation.Equiv.refl _) (Fin.cases (Representation.Equiv.refl _) finZeroElim)
    let e := SegmentSocleDerivativesProof.blockTensorEquiv D h
    change (balancedShahidiSourceTensorEquiv T ha hb A B s).toLinearMap ∘ₗ
          (D).blockTensor (fun i => (twistedBlocks T D π (balancedTwoBlockParameter s) i).representation)
            (((D).leviEquiv F.Carrier).symm x) =
        (twist (pairTwist (F := F) ha hb s) ρ) (((D).leviEquiv F.Carrier).symm x) ∘ₗ
          (balancedShahidiSourceTensorEquiv T ha hb A B s).toLinearMap
    rw [← twistedPair_eq_pairTwist ha hb A B s]
    exact e.toIntertwiningMap.isIntertwining' (((D).leviEquiv F.Carrier).symm x)

variable (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))

local notation "sign" => ((ω 0 (-1) : ℂ) ^ b)
local notation "Es" => balancedShahidiSourceEquiv T ha hb A B
local notation "Et" => balancedShahidiTargetEquiv T ha hb A B
local notation "At" => balancedTwoBlockParameter

private abbrev SwapMapAt (t : Fin 2 → ℂ) :=
  InducedMap T D (B' := permutedShape D τ) π t
    (permutedBlocks («T» := T) (B := D) τ π) (permutedParameter (B := D) τ t)

private abbrev BalancedSwapMap (s : ℂ) := SwapMapAt ha hb A B (At s)

/-- Convert a signed two-block Weyl operator to the unsigned operator between
the source and target models of Shahidi. -/
def unsignedBalancedIntertwiner (s : ℂ)
    (L : BalancedSwapMap ha hb A B s) :
    Representation.IntertwiningMap
      ((T).shahidiSource ha hb s A.representation B.representation)
      ((T).shahidiTarget ha hb s A.representation B.representation) :=
  sign⁻¹ • (Et s).toIntertwiningMap.comp (L.comp (Es s).symm.toIntertwiningMap)

set_option maxHeartbeats 850000 in
/-- On a source section given in the balanced model, the unsigned map
applies the signed operator and divides by the lift contribution. -/
theorem unsignedBalancedIntertwiner_apply (s : ℂ)
    (L : BalancedSwapMap ha hb A B s) (f : induced T D π (At s)) :
    unsignedBalancedIntertwiner ha hb A B ω s L (Es s f) = sign⁻¹ • Et s (L f) := by
  change sign⁻¹ • Et s (L ((Es s).symm (Es s f))) = sign⁻¹ • Et s (L f)
  rw [(Es s).symm_apply_apply]

set_option maxHeartbeats 1000000 in
/-- Removing the sign and changing the models preserve nonvanishing. -/
theorem unsignedBalancedIntertwiner_ne_zero (s : ℂ)
    (L : BalancedSwapMap ha hb A B s) (hL : L ≠ 0) :
    unsignedBalancedIntertwiner ha hb A B ω s L ≠ 0 := by
  intro h
  apply hL
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have he := congrArg (fun M => M (Es s f)) h
  rw [unsignedBalancedIntertwiner_apply] at he
  change sign⁻¹ • Et s (L f) = 0 at he
  have hzero := (smul_eq_zero.mp he).resolve_left (inv_ne_zero (pow_ne_zero _ (Units.ne_zero _)))
  change L f = 0
  apply (Et s).toLinearEquiv.injective
  rw [map_zero]
  change Et s (L f) = 0
  exact hzero

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- On the convergence domain, the transported two-block operator computes
the unsigned weak integral with the rectangular product measure. -/
theorem hasIntertwiningIntegral_unsignedBalancedIntertwiner
    (ν : AdditiveHaarMeasure F.Carrier)
    (hν : SigmaFinite ν.measure)
    (hω : ∀ k, HasScalarCharacter (π k).representation GeneralLinear.scalar (ω k))
    (s : ℂ)
    {L : BalancedSwapMap ha hb A B s}
    (hL : IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ π (At s) L)
    (f : (T).ShahidiSourceSpace ha hb s A.representation B.representation) :
    HasIntertwiningIntegral a b ρ (rectangularMeasure ν b a)
      ((T).shahidiSourceEval ha hb s A.representation B.representation f)
      (fun g => pairFlip.symm ((T).shahidiTargetEval ha hb s A.representation B.representation
        (unsignedBalancedIntertwiner ha hb A B ω s L f) g)) := by
  let := (T).leviTopologicalGroup D
  intro g
  let v := (Es s).symm f
  let U := balancedShahidiSourceTensorEquiv T ha hb A B s
  let W := balancedShahidiTargetTensorEquiv T ha hb A B s
  let r := tensorReindex («T» := T) (B := D) π τ
  let y := inducedEval («π» := permutedBlocks τ π) (s := permutedParameter τ (At s)) (L v) g
  have hi := intertwiningIntegral_twoBlocks ha hb («T» := T) ν hν π hω (At s) (A := L) hL v g
  have hmap := SmoothWeakIntegral.HasIntegral.map_of_comp hi
    ((D).leviEquiv F.Carrier).symm.toMonoidHom
    ((D).leviEquivContinuous F.Carrier).symm.continuous
    (balancedInducingMap ha hb A B s)
  change SmoothWeakIntegral.HasIntegral (twist (pairTwist (F := F) ha hb s) ρ)
    (rectangularMeasure ν b a)
    (fun x => U (intertwiningIntegrand a b g (inducedEval («π» := π) (s := At s) v) x))
    (U (sign⁻¹ • r.symm y)) at hmap
  have hi' := (SmoothWeakIntegral.hasIntegral_twist_iff ρ (rectangularMeasure ν b a)
    (pairTwist (F := F) ha hb s) (pairTwist_isOpen_ker ha hb s)).mp hmap
  have hsource : (fun x => U (intertwiningIntegrand a b g
      (inducedEval («π» := π) (s := At s) v) x)) =
      intertwiningIntegrand a b g ((T).shahidiSourceEval ha hb s A.representation B.representation f) := by
    funext x
    simp only [intertwiningIntegrand_apply]
    rw [← balancedShahidiSourceEquiv_eval T ha hb A B s v, (Es s).apply_symm_apply f]
  have htensor : U (r.symm y) = pairFlip.symm (W y) := by
    apply pairFlip.injective
    rw [LinearEquiv.apply_symm_apply, ← balancedShahidiTargetTensorEquiv_reindex T ha hb A B s,
      LinearEquiv.apply_symm_apply]
  have hval : U (sign⁻¹ • r.symm y) = pairFlip.symm
      ((T).shahidiTargetEval ha hb s A.representation B.representation
        (unsignedBalancedIntertwiner ha hb A B ω s L f) g) := by
    rw [map_smul, htensor, ← map_smul]
    congr 1
    change sign⁻¹ • W y = (T).shahidiTargetEval ha hb s A.representation B.representation
      (sign⁻¹ • Et s (L v)) g
    rw [← (T).shahidiTargetFunction_apply, map_smul, Pi.smul_apply, (T).shahidiTargetFunction_apply,
      balancedShahidiTargetEquiv_eval]
  rwa [hsource, hval] at hi'

local notation "active" => fun s : ℂ => adjacentSlice (0 : Fin 2) (fun _ => s)

private theorem active_add_eq_balanced (s : ℂ) :
    (fun i => (active s) i + -(s / 2)) = At s := by
  funext i
  fin_cases i
  · simp [adjacentSlice, balancedTwoBlockParameter]
    ring
  · simp [adjacentSlice, balancedTwoBlockParameter]

private abbrev ActiveSwapMap (s : ℂ) := SwapMapAt ha hb A B (active s)

/-- Shift the active two-block parameter \((s,0)\) by the common exponent
\(-s/2\) to obtain the balanced operator. -/
def balancedIntertwinerOfActive (s : ℂ) (L : ActiveSwapMap ha hb A B s) :
    BalancedSwapMap ha hb A B s :=
  Eq.ndrec (motive := SwapMapAt ha hb A B)
    (centerShiftMap («T» := T) (B := D) (-(s / 2)) L) (active_add_eq_balanced s)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- The shift of an active operator takes the flat extension of an input to
the flat extension of its output. -/
theorem balancedIntertwinerOfActive_apply_extendParameter (s : ℂ)
    (L : ActiveSwapMap ha hb A B s) (f : induced T D π (active s)) :
    balancedIntertwinerOfActive ha hb A B s L (extendParameter f (At s)) =
      extendParameter (L f) (permutedParameter (B := D) τ (At s)) := by
  have he (t : Fin 2 → ℂ) (h : (fun i => active s i + -(s / 2)) = t) :
      (Eq.ndrec (motive := SwapMapAt ha hb A B)
          (centerShiftMap («T» := T) (B := D) (-(s / 2)) L) h) (extendParameter f t) =
        extendParameter (L f) (permutedParameter (B := D) τ t) := by
    subst t
    exact centerShiftMap_apply (-(s / 2)) L f
  exact he _ (active_add_eq_balanced s)

private theorem isIntertwiningIntegral_parameter_eq (ν : AdditiveHaarMeasure F.Carrier)
    {t t' : Fin 2 → ℂ} {L : SwapMapAt ha hb A B t} (h : t = t')
    (hL : IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ π t L) :
    IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ π t'
      (Eq.ndrec (motive := SwapMapAt ha hb A B) L h) := by
  subst t'
  exact hL

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- The weak integral on the active slice transports to the balanced line. -/
theorem isIntertwiningIntegral_balancedOfActive (ν : AdditiveHaarMeasure F.Carrier)
    (s : ℂ) {L : ActiveSwapMap ha hb A B s}
    (hL : IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ π (active s) L) :
    IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ π (At s)
      (balancedIntertwinerOfActive ha hb A B s L) := by
  unfold balancedIntertwinerOfActive
  exact isIntertwiningIntegral_parameter_eq ha hb A B ν (active_add_eq_balanced s)
    (hL.centerShift (-(s / 2)))

private theorem active_convergence {s : ℂ} {c : ℝ} (hs : c < s.re) :
    ∀ ij ∈ permutationInversions 2 τ, c < ((active s) ij.1 - (active s) ij.2).re := by
  intro ⟨i, j⟩ hij
  have hlt : i < j := ((mem_permutationInversions_iff 2 τ (i, j)).mp hij).1
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 1 := Fin.ext (by omega)
  subst i
  subst j
  simpa [adjacentSlice] using hs

/-- Rational presentation for the exchange of the two inducing blocks. -/
abbrev TwoBlockIntertwinerPresentation :=
  RationalFamily («T» := T) (B := D) (B' := permutedShape D τ) π
    (permutedBlocks («T» := T) (B := D) τ π) id (permutedParameter (B := D) τ)

set_option maxHeartbeats 1500000 in
/-- The value of the presentation on the active slice, transported to the
unsigned models at the balanced parameter. -/
def unsignedActiveIntertwiner (P : TwoBlockIntertwinerPresentation ha hb A B) (s : ℂ) :
    Representation.IntertwiningMap
      ((T).shahidiSource ha hb s A.representation B.representation)
      ((T).shahidiTarget ha hb s A.representation B.representation) :=
  unsignedBalancedIntertwiner ha hb A B ω s
    (balancedIntertwinerOfActive ha hb A B s (P.value (active s)))

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2200000 in
/-- On a flat section the active numerator and denominator give the
unsigned value in the balanced target model. -/
theorem unsignedActiveIntertwiner_apply_flat (P : TwoBlockIntertwinerPresentation ha hb A B)
    (s : ℂ) (v : induced T D π 0) :
    unsignedActiveIntertwiner ha hb A B ω P s (Es s (extendParameter v (At s))) =
      (sign⁻¹ * (P.denAt (active s))⁻¹) •
        Et s (extendParameter (P.num (active s) (extendParameter v (active s)))
          (permutedParameter (B := D) τ (At s))) := by
  let t := active s
  let u := extendParameter v t
  have he : extendParameter u (At s) = extendParameter v (At s) := by
    exact compactRestriction_injective («T» := T) (B := D) («π» := π) (At s)
      ((compactRestriction_extendParameter u (At s)).trans
        ((compactRestriction_extendParameter v t).trans
          (compactRestriction_extendParameter v (At s)).symm))
  unfold unsignedActiveIntertwiner
  rw [← he, unsignedBalancedIntertwiner_apply, balancedIntertwinerOfActive_apply_extendParameter]
  let e := extendParameterEquiv (permutedBlocks («T» := T) (B := D) τ π)
    (permutedParameter (B := D) τ t) (permutedParameter (B := D) τ (At s))
  change sign⁻¹ • Et s (e ((P.denAt t)⁻¹ • P.num t u)) =
    (sign⁻¹ * (P.denAt t)⁻¹) • Et s (e (P.num t u))
  rw [map_smul, map_smul, smul_smul]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- On a right half-plane the balanced transport of the value on the active slice
computes the actual intertwining integral. -/
theorem twoBlockIntertwinerPresentation_on_halfPlane (ν : AdditiveHaarMeasure F.Carrier)
    (P : TwoBlockIntertwinerPresentation ha hb A B)
    (hP : IsUnnormalizedPresentation («T» := T) (B := D) ν.measure τ π P) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re →
      P.IsRegularAt (active s) ∧
      IsIntertwiningIntegral («T» := T) (B := D) ν.measure τ π (At s)
        (balancedIntertwinerOfActive ha hb A B s (P.value (active s))) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨hregular, hvalue⟩ := hc (active s) (active_convergence hs)
  exact ⟨hregular, isIntertwiningIntegral_balancedOfActive ha hb A B ν s hvalue⟩

end Langlands.Shahidi
