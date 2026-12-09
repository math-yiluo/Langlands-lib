import Langlands.Representation.NormalizedIntertwining.CocycleLeviCoefficient
import Langlands.Representation.NormalizedIntertwining.CocycleWhittakerContinuation
import Langlands.Representation.NormalizedIntertwining.SegmentCenterShift
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Langlands.Representation.NormalizedIntertwining.ShahidiBalancedJacquetStatement
import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.Representation.Shahidi.LeviLocalCoefficient

/-! # Whittaker functionals of the two-block inductions at all parameters

The extended Jacquet functionals of the balanced line are transported to every
parameter `s` of the two-block induction by the flat transport to the balanced parameter of
`s 0 - s 1`; the intertwining integrals commute with this transport. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory Plancherel RankinSelberg

universe uF uV

section CenterShift

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B}

/-- Flat transport composes. -/
theorem extendParameterEquiv_comp_apply (a b c : Fin B.length → ℂ) (f : induced T B π a) :
    extendParameterEquiv π b c (extendParameterEquiv π a b f) = extendParameterEquiv π a c f := by
  apply compactRestriction_injective (π := π) c
  simp only [compactRestriction_extendParameterEquiv]

/-- Flat transport from a parameter to itself is the identity. -/
theorem extendParameterEquiv_refl_apply (a : Fin B.length → ℂ) (f : induced T B π a) :
    extendParameterEquiv π a a f = f :=
  compactRestriction_injective (π := π) a (compactRestriction_extendParameterEquiv a a f)

/-- The flat transport between two parameters differing by a common shift commutes with the
intertwining integrals at the two parameters. -/
theorem extendParameterEquiv_intertwiningIntegral [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} {σ : Equiv.Perm (Fin B.length)} {s s' : Fin B.length → ℂ} (c : ℂ)
    (hs : ∀ i, s' i = s i + c)
    {A : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    {A' : InducedMap T B π s' (permutedBlocks σ π) (permutedParameter σ s')}
    (hA : IsIntertwiningIntegral μ σ π s A) (hA' : IsIntertwiningIntegral μ σ π s' A')
    (f : induced T B π s) :
    extendParameterEquiv (permutedBlocks σ π) (permutedParameter σ s)
        (permutedParameter σ s') (A f) = A' (extendParameterEquiv π s s' f) := by
  obtain rfl : s' = fun i => s i + c := funext hs
  obtain rfl := IsIntertwiningIntegral.unique (hA.centerShift c) hA'
  exact (centerShiftMap_apply c A f).symm

end CenterShift

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance leviContinuationTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviContinuationValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviContinuationLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviContinuationT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviContinuationSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviContinuationMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviContinuationBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance leviContinuationNonarchimedeanGroup (r : ℕ) :
    NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

variable {m n : ℕ}
    (π₀ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1

attribute [local irreducible] balancedTwoBlockParameter

set_option maxHeartbeats 1500000 in
/-- The Shahidi sections of the flat transports of a vector to the balanced line form a flat
family. -/
theorem balancedShahidiSection_isFlat (v : induced T₀ B₀ π 0) :
    IsFlatShahidiSourceFamily m n π₀.representation π₁.representation
      (fun y => balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ y
        (extendParameterEquiv π 0 (balancedTwoBlockParameter y) v)) := by
  intro z k
  let f := extendParameterEquiv π 0 (balancedTwoBlockParameter 0) v
  have hext := extendParameterEquiv_comp_apply 0 (balancedTwoBlockParameter 0)
    (balancedTwoBlockParameter z) v
  change F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation
      π₁.representation (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z
        (extendParameterEquiv π 0 (balancedTwoBlockParameter z) v)) k.val =
    F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) 0 π₀.representation
      π₁.representation (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ 0
        f) k.val
  rw [← hext]
  have h := balancedShahidiSourceEval_flat T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z 0 f k.val
  rwa [iwasawaTwist_of_mem _ k.property, Units.val_one, one_smul] at h

/-- The Whittaker functional of the source two-block induction at the parameter `s`: the flat
transport to the balanced parameter of `s 0 - s 1`, read in Shahidi's source induction,
followed by the functional `J (s 0 - s 1)`. -/
def leviSourceFunctional (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (s : Fin 2 → ℂ) : induced T₀ B₀ π s →ₗ[ℂ] ℂ :=
  (J (s 0 - s 1)).val ∘ₗ
    (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toLinearEquiv.toLinearMap ∘ₗ
    (extendParameterEquiv π s (balancedTwoBlockParameter (s 0 - s 1))).toLinearMap

/-- The difference of the two exponents, as a continuous linear form. -/
def parameterDifference : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0 -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1

/-- `parameterDifference t = t 0 - t 1`. -/
theorem parameterDifference_apply (t : Fin 2 → ℂ) : parameterDifference t = t 0 - t 1 := rfl

set_option maxHeartbeats 1500000 in
/-- If the functionals `J z` are analytic on flat families, the source functional is entire on
the flat transports of a fixed vector. -/
theorem leviSourceFunctional_isEntire (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z π₀.representation π₁.representation))
    (hJ : ∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation,
      IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f →
      ∀ z, AnalyticAt ℂ (fun y => (J y).val (f y)) z)
    (v : induced T₀ B₀ π 0) :
    IsEntire (fun t : Fin 2 → ℂ =>
      leviSourceFunctional π₀ π₁ ψ J t (extendParameterEquiv π 0 t v)) := by
  have hfun : (fun t : Fin 2 → ℂ =>
      leviSourceFunctional π₀ π₁ ψ J t (extendParameterEquiv π 0 t v)) =
      fun t => (fun y => (J y).val (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m)
        (Nat.succ_pos n) π₀ π₁ y (extendParameterEquiv π 0 (balancedTwoBlockParameter y) v)))
          (parameterDifference t) := by
    funext t
    change (J (t 0 - t 1)).val (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
      π₀ π₁ (t 0 - t 1) (extendParameterEquiv π t (balancedTwoBlockParameter (t 0 - t 1))
        (extendParameterEquiv π 0 t v))) = _
    rw [extendParameterEquiv_comp_apply]
    rfl
  rw [hfun]
  intro t _
  exact (hJ _ (balancedShahidiSection_isFlat π₀ π₁ v) (parameterDifference t)).comp
    (parameterDifference.analyticAt t)

/-- The coefficient equivalence of the target induction does not depend on the parameter. -/
theorem balancedShahidiTargetTensorEquiv_apply_eq (z z₀ : ℂ)
    (x : BlockTensor T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)) :
    balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z x =
      balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z₀ x := by
  obtain ⟨y, rfl⟩ := (tensorReindex π τ).surjective x
  rw [balancedShahidiTargetTensorEquiv_reindex, balancedShahidiTargetTensorEquiv_reindex]
  congr 1
  have he : (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      z).toLinearMap =
      (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
        z₀).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    exact (balancedShahidiSourceTensorEquiv_tprod T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      z v).trans
      (balancedShahidiSourceTensorEquiv_tprod T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
        z₀ v).symm
  exact DFunLike.congr_fun he y

/-- The rank swap preserves the maximal compact subgroup. -/
theorem swapRank_mem_maximalCompact {a b : ℕ} {k : GeneralLinear (b + a) F.Carrier}
    (hk : k ∈ maximalCompact T₀ (b + a)) :
    Shahidi.swapRank a b F.Carrier k ∈ maximalCompact T₀ (a + b) := by
  rw [GeneralLinearGroup.mem_integralSubgroup] at hk ⊢
  refine ⟨fun i j => hk.1 _ _, fun i j => ?_⟩
  rw [← map_inv]
  exact hk.2 _ _

/-- Evaluation of a vector of the exchanged source induction moved along an equality of
parameters. -/
theorem shahidiSourceEval_cast {a b : ℂ} (h : a = b)
    (X : F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m) a
      π₁.representation π₀.representation)
    (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
    F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m) b
        π₁.representation π₀.representation
        (cast (congrArg (fun y => F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n)
          (Nat.succ_pos m) y π₁.representation π₀.representation) h) X) g =
      F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m) a
        π₁.representation π₀.representation X g := by
  subst h
  rfl

/-- The Whittaker functional of the exchanged two-block induction at the parameter `σ s`, for
the transposition `σ`: the flat transport to the permuted balanced parameter of `s 0 - s 1`,
read in Shahidi's target induction and moved to the source induction of the exchanged pair at
`-(s 0 - s 1)`, followed by the functional `J' (-(s 0 - s 1))`. -/
def leviTargetFunctional (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (s : Fin 2 → ℂ) :
    induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s) →ₗ[ℂ] ℂ :=
  (J' (-(s 0 - s 1))).val ∘ₗ
    F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) (s 0 - s 1)
      π₀.representation π₁.representation ∘ₗ
    (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
      (s 0 - s 1)).toLinearEquiv.toLinearMap ∘ₗ
    (extendParameterEquiv (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ s)
      (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (s 0 - s 1)))).toLinearMap

/-- The exchanged-pair section of the flat transport of `v` to the permuted balanced
parameter of `y`; it lies in the exchanged source induction at `-y`. -/
def exchangedBalancedSection
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) (y : ℂ) :
    F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m) (-y)
      π₁.representation π₀.representation :=
  F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) y
    π₀.representation π₁.representation
    (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ y
      (extendParameterEquiv (permutedBlocks (T := T₀) (B := B₀) τ π) 0
        (permutedParameter (B := B₀) τ (balancedTwoBlockParameter y)) v))

set_option maxHeartbeats 2500000 in
/-- The values of the exchanged-pair sections on the maximal compact subgroup do not depend on
the parameter. -/
theorem exchangedBalancedSection_eval
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) (y : ℂ)
    {k : GeneralLinear (n + 1 + (m + 1)) F.Carrier}
    (hk : k ∈ maximalCompact T₀ (n + 1 + (m + 1))) :
    F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m) (-y)
        π₁.representation π₀.representation (exchangedBalancedSection π₀ π₁ v y) k =
      balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ 0
        (inducedEval v (Shahidi.swapRank (m + 1) (n + 1) F.Carrier k)) := by
  have hk' := swapRank_mem_maximalCompact hk
  refine (balancedShahidiTargetEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ y _ _).trans
    ((congrArg (balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ y)
      ?_).trans (balancedShahidiTargetTensorEquiv_apply_eq π₀ π₁ y 0 _))
  refine (inducedEval_extendParameter v _ _).trans ?_
  rw [iwasawaTwist_of_mem _ hk', Units.val_one, one_smul]

/-- The exchanged-pair sections, reparametrized by the exchanged parameter. -/
def exchangedFlatFamily
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) (w : ℂ) :
    F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m) w
      π₁.representation π₀.representation :=
  cast (congrArg (fun y => F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n)
    (Nat.succ_pos m) y π₁.representation π₀.representation) (neg_neg w))
    (exchangedBalancedSection π₀ π₁ v (-w))

/-- The exchanged flat family at `-y` is the exchanged-pair section at `y`. -/
theorem exchangedFlatFamily_neg
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) (y : ℂ) :
    exchangedFlatFamily π₀ π₁ v (-y) = exchangedBalancedSection π₀ π₁ v y := by
  have key : ∀ (y' : ℂ) (h : y' = y) (h' : F.canonicalTopologicalData.ShahidiSourceSpace
      (Nat.succ_pos n) (Nat.succ_pos m) (-y') π₁.representation π₀.representation =
        F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m) (-y)
          π₁.representation π₀.representation),
      cast h' (exchangedBalancedSection π₀ π₁ v y') = exchangedBalancedSection π₀ π₁ v y := by
    intro y' h h'
    subst h
    rfl
  exact key (-(-y)) (neg_neg y) _

/-- The exchanged flat family is a flat family of Shahidi's source induction of the exchanged
pair. -/
theorem exchangedFlatFamily_isFlat
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) :
    IsFlatShahidiSourceFamily n m π₁.representation π₀.representation
      (exchangedFlatFamily π₀ π₁ v) := by
  have h (w : ℂ) (k : maximalCompact T₀ (n + 1 + (m + 1))) :
      F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos n) (Nat.succ_pos m) w
          π₁.representation π₀.representation (exchangedFlatFamily π₀ π₁ v w) k.val =
        balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ 0
          (inducedEval v (Shahidi.swapRank (m + 1) (n + 1) F.Carrier k.val)) :=
    (shahidiSourceEval_cast π₀ π₁ (neg_neg w) _ _).trans
      (exchangedBalancedSection_eval π₀ π₁ v (-w) k.property)
  intro w k
  exact (h w k).trans (h 0 k).symm

set_option maxHeartbeats 1500000 in
/-- The target functional on a flat transport is the functional `J'` on the exchanged-pair
section. -/
theorem leviTargetFunctional_extend (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (t : Fin 2 → ℂ)
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) :
    leviTargetFunctional π₀ π₁ ψ J' t (extendParameterEquiv
        (permutedBlocks (T := T₀) (B := B₀) τ π) 0 (permutedParameter (B := B₀) τ t) v) =
      (J' (-(t 0 - t 1))).val (exchangedBalancedSection π₀ π₁ v (t 0 - t 1)) := by
  unfold leviTargetFunctional exchangedBalancedSection
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [extendParameterEquiv_comp_apply]
  rfl

set_option maxHeartbeats 1500000 in
/-- If the functionals `J' z` are analytic on flat families, the target functional is entire
on the flat transports of a fixed vector. -/
theorem leviTargetFunctional_isEntire (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (hJ' : ∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n)
        (Nat.succ_pos m) z π₁.representation π₀.representation,
      IsFlatShahidiSourceFamily n m π₁.representation π₀.representation f →
      ∀ z, AnalyticAt ℂ (fun y => (J' y).val (f y)) z)
    (v : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π) 0) :
    IsEntire (fun t : Fin 2 → ℂ =>
      leviTargetFunctional π₀ π₁ ψ J' t (extendParameterEquiv
        (permutedBlocks (T := T₀) (B := B₀) τ π) 0 (permutedParameter (B := B₀) τ t) v)) := by
  have hfun : (fun t : Fin 2 → ℂ =>
      leviTargetFunctional π₀ π₁ ψ J' t (extendParameterEquiv
        (permutedBlocks (T := T₀) (B := B₀) τ π) 0 (permutedParameter (B := B₀) τ t) v)) =
      fun t => (fun w => (J' w).val (exchangedFlatFamily π₀ π₁ v w))
        ((-parameterDifference) t) := by
    funext t
    refine (leviTargetFunctional_extend π₀ π₁ ψ J' t v).trans ?_
    rw [← exchangedFlatFamily_neg]
    rfl
  rw [hfun]
  intro t _
  exact (hJ' _ (exchangedFlatFamily_isFlat π₀ π₁ v) ((-parameterDifference) t)).comp
    ((-parameterDifference).analyticAt t)

/-- A polynomial evaluated at the spectral point of the difference of the two exponents is an
entire function of the parameter. -/
theorem isEntire_eval_spectralPoint_sub (P : Polynomial ℂ) :
    IsEntire (fun t : Fin 2 → ℂ =>
      P.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1))) := by
  have h := isEntire_regularEval T₀ (Polynomial.aeval (pairRegular T₀ (0 : Fin 2) 1 1) P)
  convert h using 1
  funext t
  rw [regularEval_aeval, regularEval_pairRegular, zpow_one]

/-- The balanced parameter of `t 0 - t 1` is `t` shifted by the mean `-(t 0 + t 1) / 2`. -/
theorem balancedTwoBlockParameter_shift (t : Fin 2 → ℂ) (i : Fin 2) :
    balancedTwoBlockParameter (t 0 - t 1) i = t i + -((t 0 + t 1) / 2) := by
  fin_cases i <;> simp [balancedTwoBlockParameter] <;> ring

/-- The difference of the exponents of the balanced parameter of `z` is `z`. -/
theorem balancedTwoBlockParameter_sub (z : ℂ) :
    balancedTwoBlockParameter z 0 - balancedTwoBlockParameter z 1 = z := by
  simp [balancedTwoBlockParameter]

/-- Clearing the denominator of a coefficient relation `k L = c⁻¹ Λ` with `c = N / D`. -/
theorem coefficient_clear {k L Λ c N D : ℂ} (hc : c = N / D) (hc0 : c ≠ 0)
    (key : k * L = c⁻¹ * Λ) : k * N * L = D * Λ := by
  subst hc
  have hN : N ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hD : D ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  rw [mul_comm k N, mul_assoc, key, inv_div, ← mul_assoc, mul_div_cancel₀ _ hN]

set_option maxHeartbeats 2500000 in
/-- The local-coefficient equation as a relation of the Whittaker functionals at every
parameter of a right half-plane: if `C` is the Levi-stabilized local coefficient of
`π₀ ⊗ π₁` and `M` presents the intertwining integral of the transposition, then for
`Re(t 0 - t 1)` large, `k C_num(q^{-(t₀-t₁)}) L'_t(M(t) f) = C_den(q^{-(t₀-t₁)}) Λ_t(f)` with
`k = ω₀(-1)^{-(n+1)}`. -/
theorem leviCoefficientEquation_halfPlane
    (ν : AdditiveHaarMeasure F.Carrier) (hν : SigmaFinite ν.measure)
    {ω : Fin 2 → (F.Carrierˣ →* ℂˣ)}
    (hω : ∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i))
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hW : ∀ z : ℂ, RankinSelberg.IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      (twoBlockInduced F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)))
    (hW' : ∀ z : ℂ, RankinSelberg.IsOfWhittakerType (n + 1 + m) (standardCharacter ψ (n + 1 + m))
      (twoBlockInduced F n m
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair (-z) π₁.representation
          π₀.representation 1)))
    (ℓ₀ : glFunctionals ψ m π₀.representation) (ℓ₁ : glFunctionals ψ n π₁.representation)
    (hℓ₀ : ℓ₀.val ≠ 0) (hℓ₁ : ℓ₁.val ≠ 0)
    (μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier)) [μJ.IsAddHaarMeasure]
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier)) [μJ'.IsAddHaarMeasure]
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation))
    (hJ : ∀ (z : ℂ) (f : twoBlockCellSubmodule F m n
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)),
      (J z).val f.val = ∫ X, Shahidi.jacquetIntegrand m n ψ (Shahidi.pairFunctional ℓ₀.val ℓ₁.val)
        (twoBlockEval F m n
          (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z π₀.representation π₁.representation 1)
          f.val) X ∂μJ)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (hJ' : ∀ (z : ℂ) (f : twoBlockCellSubmodule F n m
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 0)
        (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 1)),
      (J' z).val f.val = ∫ X, Shahidi.jacquetIntegrand n m ψ
        (Shahidi.pairFunctional ℓ₁.val ℓ₀.val)
        (twoBlockEval F n m
          (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 0)
          (F.canonicalTopologicalData.shahidiTwistedPair z π₁.representation π₀.representation 1)
          f.val) X ∂μJ')
    (M : RationalFamily π (permutedBlocks (T := T₀) (B := B₀) τ π) id
      (permutedParameter (B := B₀) τ))
    (hM : IsUnnormalizedPresentation ν.measure τ π M) (C : RatFunc ℂ)
    (hC : F.canonicalTopologicalData.IsLeviShahidiLocalCoefficientFor π₀.representation
      π₁.representation ψ (rectangularMeasure ν (n + 1) (m + 1)) μJ μJ' ℓ₀.val ℓ₁.val C) :
    ∃ R : ℝ, ∀ t : Fin 2 → ℂ, R < (t 0 - t 1).re → M.IsRegularAt t ∧
      ∀ f : induced T₀ B₀ π t,
        ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹ *
            C.num.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
            leviTargetFunctional π₀ π₁ ψ J' t (M.value t f) =
          C.denom.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
            leviSourceFunctional π₀ π₁ ψ J t f := by
  obtain ⟨c₀, hc₀⟩ := hM
  obtain ⟨a, ha⟩ := hC
  have hinv (s : Fin 2 → ℂ) (hs : c₀ < (s 0 - s 1).re) :
      ∀ ij ∈ permutationInversions
        (Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)).length τ,
        c₀ < (s ij.1 - s ij.2).re := by
    rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl]
    intro ij hij
    rw [Finset.mem_singleton] at hij
    subst hij
    exact hs
  refine ⟨max c₀ a, fun t ht => ?_⟩
  let z := t 0 - t 1
  let s' := balancedTwoBlockParameter z
  have hc₀t : c₀ < (t 0 - t 1).re := lt_of_le_of_lt (le_max_left _ _) ht
  have hat : a < z.re := lt_of_le_of_lt (le_max_right _ _) ht
  obtain ⟨hreg, hAt⟩ := hc₀ t (hinv t hc₀t)
  have hAs' := (hc₀ s' (hinv s' (by rw [balancedTwoBlockParameter_sub]; exact hc₀t))).2
  refine ⟨hreg, fun f => ?_⟩
  let f' := extendParameterEquiv π t s' f
  have hcomm := extendParameterEquiv_intertwiningIntegral (-((t 0 + t 1) / 2))
    (balancedTwoBlockParameter_shift t) hAt hAs' f
  obtain ⟨hden, -, hloc⟩ := ha z hat
  obtain ⟨hc_ne, heq⟩ := hloc _ ⟨balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
    π₀ π₁ z f', rfl⟩
  have key := balancedLeviCoefficient_relation π₀ π₁ ν hν hω ψ z (hW z) (hW' z) ℓ₀ ℓ₁ hℓ₀ hℓ₁
    μJ μJ' (J z) (hJ z) (J' (-z)) (hJ' (-z)) hAs' f' _ heq
  have hL : leviTargetFunctional π₀ π₁ ψ J' t (M.value t f) =
      (J' (-z)).val (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m)
        (Nat.succ_pos n) z π₀.representation π₁.representation
        (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z
          (M.value s' f'))) := by
    rw [← hcomm]
    rfl
  have hΛ : leviSourceFunctional π₀ π₁ ψ J t f =
      (J z).val (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z f') :=
    rfl
  rw [hL, hΛ]
  exact coefficient_clear rfl hc_ne key

/-- The half-plane `R < Re(t 0 - t 1)` is open. -/
theorem isOpen_halfPlane_sub (R : ℝ) : IsOpen {t : Fin 2 → ℂ | R < (t 0 - t 1).re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp parameterDifference.continuous)

/-- The half-plane `R < Re(t 0 - t 1)` is nonempty. -/
theorem halfPlane_sub_nonempty (R : ℝ) : {t : Fin 2 → ℂ | R < (t 0 - t 1).re}.Nonempty :=
  ⟨fun i => if i = 0 then ((R + 1 : ℝ) : ℂ) else 0, by simp⟩

set_option maxHeartbeats 2500000 in
/-- Continuation of the coefficient relation: if the functionals `J z`, `J' z` are analytic on
flat families and the relation `a(t) L'_t(M(t) f) = b(t) Λ_t(f)`, with `a`, `b` polynomials in
`q^{-(t₀-t₁)}` (up to a constant), holds on a right half-plane of regular points, it holds at
every regular point of `M`. -/
theorem leviCoefficientEquation_of_halfPlane (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation))
    (hJ : ∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m)
        (Nat.succ_pos n) z π₀.representation π₁.representation,
      IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f →
      ∀ z, AnalyticAt ℂ (fun y => (J y).val (f y)) z)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (hJ' : ∀ f : ∀ z : ℂ, F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n)
        (Nat.succ_pos m) z π₁.representation π₀.representation,
      IsFlatShahidiSourceFamily n m π₁.representation π₀.representation f →
      ∀ z, AnalyticAt ℂ (fun y => (J' y).val (f y)) z)
    (M : RationalFamily π (permutedBlocks (T := T₀) (B := B₀) τ π) id
      (permutedParameter (B := B₀) τ))
    (k : ℂ) (Pa Pb : Polynomial ℂ)
    (h : ∃ R : ℝ, ∀ t : Fin 2 → ℂ, R < (t 0 - t 1).re → M.IsRegularAt t ∧
      ∀ f : induced T₀ B₀ π t,
        k * Pa.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
            leviTargetFunctional π₀ π₁ ψ J' t (M.value t f) =
          Pb.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
            leviSourceFunctional π₀ π₁ ψ J t f)
    (t : Fin 2 → ℂ) (ht : M.IsRegularAt t) (f : induced T₀ B₀ π t) :
    k * Pa.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
        leviTargetFunctional π₀ π₁ ψ J' t (M.value t f) =
      Pb.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 0 - t 1)) *
        leviSourceFunctional π₀ π₁ ψ J t f := by
  obtain ⟨R, hR⟩ := h
  exact continuedCoefficientEquation M (leviSourceFunctional π₀ π₁ ψ J)
    (leviTargetFunctional π₀ π₁ ψ J') (leviSourceFunctional_isEntire π₀ π₁ ψ J hJ)
    (leviTargetFunctional_isEntire π₀ π₁ ψ J' hJ')
    ((IsEntire.const k).mul (isEntire_eval_spectralPoint_sub Pa))
    (isEntire_eval_spectralPoint_sub Pb) (isOpen_halfPlane_sub R) (halfPlane_sub_nonempty R)
    (fun u hu => (hR u hu).1) (fun u hu => (hR u hu).2) t ht f
end Padic

end Langlands.NormalizedIntertwining
