import Langlands.Shimura.Unitary.HarrisUnitaryQuotientL2OfInvariantMeasure
import Langlands.Shimura.Unitary.HarrisUnitaryComplexQuotientDifferential
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzConstituentReal
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelSliceCover
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzSummandTrace
import Langlands.TraceFormula.L2Factorization.IrreducibleTransfer

/-! # Real representations of the irreducible level-fixed constituents

Let `W` be a nonzero closed subspace of `L²(Λ \ (G₁ × G(𝔸_f)))` consisting of vectors fixed by
the finite translations by a compact open subgroup `J`, invariant and irreducible under the
real translations by `G₁`. Some level slice embedding `L²(Δ_x \ G¹) → L²(Λ \ (G₁ × G(𝔸_f)))`
is not orthogonal to `W`, so Schur's lemma carries `W` isometrically and equivariantly onto an
irreducible closed invariant subspace of `L²(Δ_x \ G¹)`. That subspace is a
`RealRepresentation`. If the central norm-one elements act on `W` through a character `χ`, the
real representation has central character `χ`, and traces of integrated real tests on `W` are
the traces on the real representation. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open MeasureTheory Set
open Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

/-! ## A probability measure carried by a compact open subgroup -/

section LevelProbability

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A compact open subgroup `K` carries a probability measure, invariant under left translation
by `K`: the Haar measure restricted to `K` and divided by the volume of `K`. -/
theorem exists_levelProbability (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    ∃ κ : Measure G, IsProbabilityMeasure κ ∧
      (∀ k ∈ K, MeasurePreserving (fun g => k * g) κ κ) ∧ ∀ᵐ g ∂κ, g ∈ K := by
  let μ : Measure G := Measure.haar
  have hKm : MeasurableSet (K : Set G) := K.isOpen.measurableSet
  have h0 : μ (K : Set G) ≠ 0 := K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩
  have hT : μ (K : Set G) ≠ ⊤ := hK.measure_lt_top.ne
  refine ⟨(μ (K : Set G))⁻¹ • μ.restrict (K : Set G), ⟨?_⟩, fun k hk => ?_, ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel h0 hT]
  · have hpre : (fun g => k * g) ⁻¹' (K : Set G) = (K : Set G) := by
      ext g
      exact K.toSubgroup.mul_mem_cancel_left hk
    have hmp := (measurePreserving_mul_left μ k).restrict_preimage hKm
    rw [hpre] at hmp
    refine ⟨measurable_const_mul k, ?_⟩
    rw [Measure.map_smul, hmp.map_eq]
    exact (measurable_const_mul k).aemeasurable
  · exact Measure.ae_smul_measure (ae_restrict_mem hKm) _

end LevelProbability

/-! ## Central characters through the norm-one slice -/

section CentralCharacter

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- An action of the real group in which every point acts as its positive scalar part, through
`χ`, times its norm-one part has central character `χ` as soon as the central norm-one points
act through `χ`. -/
theorem hasCentralCharacter_of_normOne (τ : σ.Points ℝ →* (V →L[ℂ] V))
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (hτ : ∀ g v, τ g v = (χ (scalarCentral σ (scale σ g)) : ℂ) • τ (normalized σ g).val v)
    (hz : ∀ (z : Subgroup.center (σ.Points ℝ)) (_ : (z : σ.Points ℝ) ∈ normOne σ) (v : V),
      τ z v = (χ z : ℂ) • v) :
    HasCentralCharacter σ (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp τ) χ := by
  intro z v
  let z₁ : Subgroup.center (σ.Points ℝ) := (scalarCentral σ (scale σ (z : σ.Points ℝ)))⁻¹ * z
  have hz₁ : (normalized σ (z : σ.Points ℝ)).val = (z₁ : σ.Points ℝ) := rfl
  change τ z v = (χ z : ℂ) • v
  rw [hτ, hz₁, hz z₁ (normalized σ (z : σ.Points ℝ)).2 v, smul_smul, ← Units.val_mul,
    ← map_mul, mul_inv_cancel_left]

/-- In the extension of a norm-one action, every point acts as its positive scalar part, through
`χ`, times its norm-one part. -/
theorem extendNormOneAction_apply_normalized (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ)
    (π : normOne σ →* (V →L[ℂ] V)) (g : σ.Points ℝ) (v : V) :
    extendNormOneAction σ χ π g v =
      (χ (scalarCentral σ (scale σ g)) : ℂ) •
        extendNormOneAction σ χ π (normalized σ g).val v := by
  rw [extendNormOneAction_apply_normOne, extendNormOneAction_apply]
  rfl

end CentralCharacter

/-! ## The level slices of an irreducible level-fixed subspace -/

open scoped Matrix.Norms.Operator in
private theorem secondCountableTopology_harrisUnitaryGroup' {m : ℕ} {I : Type} [Fintype I]
    [DecidableEq I] {d : I} : SecondCountableTopology (HarrisUnitaryGroup m I d) :=
  Langlands.LinearLieGroup.secondCountableTopology_subgroup _

section Slice

open NumberField AlgebraInvolution
open scoped Classical

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => (normOne D.rationalInvolution)
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution
local notation "H" => QuotientPoints D.rationalInvolution
local notation "Gℝ" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "Λ" => rationalSubgroup D.rationalInvolution

/-- **Transfer of an irreducible subspace to a Harris quotient.** Let `α` be a representation of
the norm-one group `G₁` on a Hilbert space with a nonzero complete invariant irreducible
subspace `W`, on which the central norm-one points act through the central character `χ`. An
isometric map `U` from `W` to the `L²` space of a compact Harris quotient `Δ \ G¹` that
intertwines `α` with right translation through the Harris chart yields a `RealRepresentation`
with central character `χ`, on the range of `U`, unitarily equivalent to `W` on `G₁`. -/
theorem exists_realRepresentation_of_linearIsometry
    (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))
    {Δ : Subgroup (HarrisUnitaryGroup n (E →+* ℝ) C.distinguished)}
    [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)]
    (L : HarrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished Δ)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (β : G₁ →* (X →L[ℂ] X)) (W : Submodule ℂ X) [CompleteSpace W]
    (hW : ∀ (a : G₁), ∀ x ∈ W, β a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ X, U ≤ W → IsClosed (U : Set X) →
      (∀ (a : G₁), ∀ x ∈ U, β a x ∈ U) → U = ⊥ ∨ U = W) (hW0 : W ≠ ⊥)
    (U : W →ₗᵢ[ℂ] Lp ℂ 2 L.measure)
    (hU : ∀ (a : G₁) (y : W),
      U (restrictAction β W hW a y) = L.rightAction (harrisNormOneChart D C hpos a) (U y))
    (χ : Subgroup.center (Gℝ) →* ℂˣ) (s : ℂ) (hχ : Continuous χ)
    (hχ' : HasDerivAt
      (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hω : ∀ (z : Subgroup.center (Gℝ)) (hz : (z : Gℝ) ∈ normOne σ),
      ∀ x ∈ W, β ⟨z, hz⟩ x = (χ z : ℂ) • x) :
    ∃ ρ : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter σ ρ.linearAction χ ∧
      ∃ e : W ≃ₗᵢ[ℂ] ρ.Space, ∀ (a : G₁) (y : W),
        e (restrictAction β W hW a y) = ρ.action a.val (e y) := by
  let γ : G₁ →* (Lp ℂ 2 L.measure →L[ℂ] Lp ℂ 2 L.measure) :=
    L.rightAction.comp (harrisNormOneChart D C hpos).toMonoidHom
  have hU' : ∀ (a : G₁) (y : W), U (restrictAction β W hW a y) = γ a (U y) := hU
  let H' : Submodule ℂ (Lp ℂ 2 L.measure) := LinearMap.range U.toLinearMap
  have : CompleteSpace H' := (isClosed_range_linearIsometry U).completeSpace_coe
  have hHi : ∀ g f, f ∈ H' → L.rightAction g f ∈ H' := by
    intro g f hf
    have h := range_linearIsometry_invariant U hU' ((harrisNormOneChart D C hpos).symm g) f hf
    have he : (harrisNormOneChart D C hpos) ((harrisNormOneChart D C hpos).symm g) = g :=
      (harrisNormOneChart D C hpos).apply_symm_apply g
    rw [← he]
    exact h
  have hH0 : H' ≠ ⊥ := range_linearIsometry_ne_bot U hW0
  have hHirr : ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H' →
      IsClosed (T : Set (Lp ℂ 2 L.measure)) →
      (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H' :=
    fun T hT hTc hTi =>
      range_linearIsometry_irreducible hWirr U hU' T hT hTc
        (fun g y hy => hTi ((harrisNormOneChart D C hpos) g) y hy)
  let ρ := constituentRealRepresentation D C L (harrisUnitarySmoothDifferential Δ)
    (isHarrisUnitarySmoothQuotientDifferential Δ) H' hHi hH0 hHirr hpos χ s hχ hχ'
  have hρ (a : G₁) :
      ρ.action a.val = constituentAction L H' hHi ((harrisNormOneChart D C hpos) a) :=
    constituentRealRepresentation_action_normOne D C L (harrisUnitarySmoothDifferential Δ)
      (isHarrisUnitarySmoothQuotientDifferential Δ) H' hHi hH0 hHirr hpos χ s hχ hχ' a
  have hint : ∀ (a : G₁) (y : W), linearIsometryRangeEquiv U (restrictAction β W hW a y) =
      ρ.action a.val (linearIsometryRangeEquiv U y) := by
    intro a y
    rw [hρ]
    exact Subtype.ext (hU a y)
  refine ⟨ρ, ?_, linearIsometryRangeEquiv U, hint⟩
  refine hasCentralCharacter_of_normOne σ ρ.action χ (fun g v => ?_) (fun z hz v => ?_)
  · exact extendNormOneAction_apply_normalized σ χ _ g v
  · obtain ⟨y, rfl⟩ := (linearIsometryRangeEquiv U).surjective v
    have h := hint ⟨z, hz⟩ y
    have hy : restrictAction β W hW ⟨z, hz⟩ y = (χ z : ℂ) • y :=
      Subtype.ext (hω z hz y y.2)
    rw [hy, map_smul] at h
    exact h.symm

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance :
    MeasurableSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution) :=
  borel (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)
private local instance : BorelSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution) :=
  ⟨rfl⟩

variable (μH : Measure (QuotientPoints D.rationalInvolution))
  (ν : Measure (LeftQuotient (rationalSubgroup D.rationalInvolution)))
  (hν : IsCompatible (rationalSubgroup D.rationalInvolution) μH Measure.count ν)
  [T2Space (QuotientPoints D.rationalInvolution)]
  [LocallyCompactSpace (QuotientPoints D.rationalInvolution)]
  [SecondCountableTopology (QuotientPoints D.rationalInvolution)]
  [DiscreteTopology (rationalSubgroup D.rationalInvolution)]
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup D.rationalInvolution))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution)]
  (J : OpenSubgroup (AlgebraInvolution.FiniteAdelicPoints D.rationalInvolution))
  (hpos : ∀ g : normOne D.rationalInvolution, 0 < (multiplier D.rationalInvolution g.val : ℝ))

local notation "V" => Lp ℂ 2 ν
local notation "α" => quotientRealAction D.rationalInvolution μH ν hν
local notation "η" => harrisNormOneChart D C hpos

/-- The Harris quotient package of the slice quotient `Δ_x \ G¹` over `x`, with the slice
measure and its right regular representation. -/
def levelSliceQuotientL2 (x : Gf) :
    HarrisUnitaryQuotientL2 n (E →+* ℝ) C.distinguished (levelSliceSubgroup σ η J x) :=
  letI : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  letI : ν.Regular := hν.regular
  letI : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  letI : CompactSpace (LeftQuotient (levelSliceSubgroup σ η J x)) :=
    compactSpace_levelSliceQuotient σ η J x
  letI : (levelSliceMeasure σ η J x ν).IsOpenPosMeasure :=
    isOpenPosMeasure_levelSliceMeasure σ η J x ν
  harrisUnitaryQuotientL2OfInvariantMeasure n (E →+* ℝ) C.distinguished
    (levelSliceSubgroup σ η J x) (levelSliceMeasure σ η J x ν)
    (levelSliceMeasure_rightInvariant σ η J x ν hν.right_invariant)
    (continuous_levelSliceRightRegular_apply σ η J x ν hν.right_invariant)

/-- A nonzero level-fixed vector is not orthogonal to the image of some slice embedding. -/
theorem exists_inner_levelSliceEmbedding_ne_zero
    (hJ : IsCompact (J : Set Gf)) {w : V}
    (hwJ : w ∈ quotientLevelFixed σ μH ν hν J.toSubgroup) (hw0 : w ≠ 0) :
    ∃ (x : Gf) (φ : Lp ℂ 2 (levelSliceMeasure σ η J x ν)),
      inner ℂ (levelSliceEmbedding σ η J x ν φ) w ≠ 0 := by
  let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  have : LocallyCompactSpace (HarrisUnitaryGroup n (E →+* ℝ) C.distinguished) :=
    locallyCompactSpace_harrisUnitaryGroup (d := C.distinguished)
  have : SecondCountableTopology (HarrisUnitaryGroup n (E →+* ℝ) C.distinguished) :=
    secondCountableTopology_harrisUnitaryGroup'
  have : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  obtain ⟨κ, hκp, hκ, hκJ⟩ := exists_levelProbability J hJ
  by_contra hne
  refine hw0 (eq_zero_of_inner_levelSliceEmbedding_eq_zero σ η J κ ν hν.right_invariant hJ hκ hκJ
    w hwJ fun x φ => ?_)
  by_contra h
  exact hne ⟨x, φ, h⟩

include hpos in
/-- **The real representation of an irreducible level-fixed subspace.** Let `W` be a nonzero
complete subspace of `L²(Λ \ (G₁ × G(𝔸_f)))` of vectors fixed by the finite translations by
the compact open subgroup `J`, invariant and irreducible under the real translations `α`, on
which the central norm-one points act through the central character `χ`. Then there is a
`RealRepresentation` with central character `χ` and a unitary equivalence from `W` to its
space intertwining `α` with the real representation on the norm-one group. -/
theorem exists_realRepresentation_levelFixed (hJ : IsCompact (J : Set Gf))
    (W : Submodule ℂ V) [CompleteSpace W]
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW0 : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (χ : Subgroup.center (Gℝ) →* ℂˣ) (s : ℂ) (hχ : Continuous χ)
    (hχ' : HasDerivAt
      (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hω : ∀ (z : Subgroup.center (Gℝ)) (hz : (z : Gℝ) ∈ normOne σ),
      ∀ x ∈ W, α ⟨z, hz⟩ x = (χ z : ℂ) • x) :
    ∃ ρ : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter σ ρ.linearAction χ ∧
      ∃ e : W ≃ₗᵢ[ℂ] ρ.Space, ∀ (a : G₁) (x : W),
        e (restrictAction α W hW a x) = ρ.action a.val (e x) := by
  let : T2Space (LeftQuotient Λ) := leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  have : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨x, φ, hφ⟩ :=
    exists_inner_levelSliceEmbedding_ne_zero D C μH ν hν J hpos hJ (hWJ hwW) hw0
  let L := levelSliceQuotientL2 D C μH ν hν J hpos x
  let β : G₁ →* (Lp ℂ 2 L.measure →L[ℂ] Lp ℂ 2 L.measure) := L.rightAction.comp (η).toMonoidHom
  let E : Lp ℂ 2 L.measure →L[ℂ] V := (levelSliceEmbedding σ η J x ν).toContinuousLinearMap
  have hE : ∀ g f, E (β g f) = α g (E f) :=
    fun g f => levelSliceEmbedding_rightRegular σ η J x ν hν.right_invariant g f
  obtain ⟨U, hU⟩ := exists_linearIsometry_intertwining_of_inner_ne_zero α β
    (inner_quotientRealAction σ μH ν hν) (fun g => L.inner_preserving ((η) g)) W hW hWirr E hE
    hwW (φ := φ) hφ
  have : DiscreteTopology (levelSliceSubgroup σ η J x) :=
    discreteTopology_levelSliceSubgroup σ η J x hJ
  have : CompactSpace (LeftQuotient (levelSliceSubgroup σ η J x)) :=
    compactSpace_levelSliceQuotient σ η J x
  exact exists_realRepresentation_of_linearIsometry D C hpos L α W hW hWirr hW0 U hU χ s hχ hχ' hω

include hpos in
/-- **Traces on an irreducible level-fixed subspace.** Under the hypotheses of
`exists_realRepresentation_levelFixed`, there is a `RealRepresentation` with central character
`χ` such that every trace `c` of the integrated test `f` on it, in the sense of
`RealRepresentation.HasTrace`, is the trace of a trace-class operator on `W` given by
integrating `f` against the real translations. -/
theorem exists_realRepresentation_traceClass_levelFixed (hJ : IsCompact (J : Set Gf))
    (W : Submodule ℂ V) [CompleteSpace W]
    (hWJ : W ≤ quotientLevelFixed σ μH ν hν J.toSubgroup) (hW0 : W ≠ ⊥)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ (a : G₁), ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (χ : Subgroup.center (Gℝ) →* ℂˣ) (s : ℂ) (hχ : Continuous χ)
    (hχ' : HasDerivAt
      (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hω : ∀ (z : Subgroup.center (Gℝ)) (hz : (z : Gℝ) ∈ normOne σ),
      ∀ x ∈ W, α ⟨z, hz⟩ x = (χ z : ℂ) • x)
    (μ₁ : Measure G₁) (f : Gℝ → ℂ) :
    ∃ ρ : RealRepresentation.{0, 0, 0, 0} D C, HasCentralCharacter σ ρ.linearAction χ ∧
      ∀ c : ℂ, ρ.HasTrace μ₁ f c →
        ∃ T : W →L[ℂ] W, IsTraceClass T ∧ operatorTrace T = c ∧
          ∀ y : W, Integrable (fun a : G₁ => f a • restrictAction α W hW a y) μ₁ ∧
            T y = ∫ a : G₁, f a • restrictAction α W hW a y ∂μ₁ := by
  obtain ⟨ρ, hρ, e, he⟩ := exists_realRepresentation_levelFixed D C μH ν hν J hpos hJ W hWJ hW0
    hW hWirr χ s hχ hχ' hω
  exact ⟨ρ, hρ, fun c hc => exists_integral_traceClass_of_linearIsometryEquiv μ₁ e
    (fun a => restrictAction α W hW a) (fun a => ρ.action a.val) he (fun a => f a) c hc⟩

end Slice

end Langlands.Shimura.KottwitzGlobal
