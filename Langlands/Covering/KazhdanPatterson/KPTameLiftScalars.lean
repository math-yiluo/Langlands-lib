import Langlands.Covering.KazhdanPatterson.KPTameLiftParameter
import Langlands.Covering.KazhdanPatterson.KPLinearLiftCharacter
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Representation.Unramified.SphericalHeckeDetermination

/-! # Detecting tame lift parameters by finitely many distribution values -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

/-- Values of the lift distribution indexed by a cuspidal class on the normalized
standard power tests. The zero distribution is used if no lift exists. -/
def tameLiftScalars :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure], Fvˣ → CuspidalOperatorRealization.IsoClass K r →
      Fin (r + 2) → ℂ := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ ϖ A i
  exact kpLinearLiftCharacter (e v) C.ε.property D μ A
    (Character.cornerTestFunction μ U hU (kpCoverStandardTest σ μ U hU ϖ i))

/-- Under Mezo's first assumption the lift condition is a finite list of
scalar equations. The last equation forces a spherical lift to exist. -/
theorem hasTameLiftParameter_iff_scalars (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) (S : CuspidalOperatorRealization K r)
      (u : Eigenvalues (r + 1)),
    C.HasTameLiftParameter v hv e μ ϖ S u ↔
      ∀ i, standardHeckeScalar E u i = C.tameLiftScalars v hv e μ ϖ S.isoClass i := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ ϖ S u
  let f := kpCoverStandardTest σ μ U hU ϖ
  let t := fun i => Character.cornerTestFunction μ U hU (f i)
  change _ ↔ ∀ i, standardHeckeScalar E u i =
    kpLinearLiftCharacter (e v) C.ε.property D μ S.isoClass (t i)
  constructor
  · rintro ⟨Wt, W, _, _, _, _, τt, τ, ha, hd, rfl, hlin, hl⟩ i
    rw [kpLinearLiftCharacter_eq C.hcoeff kpGoodRegularSupport hr h1 D μ ha hlin hl]
    exact kpCoverStandardParameter_spec σ μ U hU ϖ τt ha hd E i
  · intro hs
    have hn := standardHeckeScalar_last_ne_zero E u
    rw [hs] at hn
    unfold kpLinearLiftCharacter at hs hn
    split at hs
    · rename_i hex
      rw [dite_eq_left hex] at hn
      obtain ⟨S', W, Wt, _, _, _, _, τ, τt, ha, hS, hlin, hl, he⟩ := hex.choose_spec
      rw [he] at hn
      have hne : fixedVectors τt (D).lift.range ≠ ⊥ := by
        intro hz
        apply hn
        exact Character.distribution_cornerTestFunction_of_finrank_eq_zero μ τt ha U hU
          (show Module.finrank ℂ (fixedVectors τt (D).lift.range) = 0 by rw [hz]; simp) _
      have hdiag (a b : Fin (r+1) → Fvˣ) :
          σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
        rw [kpFinitePlaceTwistedCocycle_apply]
        exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
      have hd := kpTameSphericalFixedLine (C.tameSplit_normalized v hv)
        (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
        (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
        Hv c (Or.inr rfl) hdiag εv τt ha hl.1 hl.2.1 hne
      refine ⟨Wt, W, inferInstance, inferInstance, inferInstance, inferInstance, τt, τ, ha, hd,
        ?_, hlin.of_isoClass_eq hS, hl⟩
      apply eq_of_standardHeckeScalar_eq E
      intro i
      rw [hs, he]
      exact (kpCoverStandardParameter_spec σ μ U hU ϖ τt ha hd E i).symm
    · rename_i hno
      rw [dite_eq_right hno] at hn
      exact (hn rfl).elim

/-- The parameter of a spherical source is unique even across different
realizations of the same cuspidal class. -/
theorem tameLiftParameter_unique (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c) :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ)
      {S S' : CuspidalOperatorRealization K r} {u u' : Eigenvalues (r + 1)},
    S.isoClass = S'.isoClass → C.HasTameLiftParameter v hv e μ ϖ S u →
    C.HasTameLiftParameter v hv e μ ϖ S' u' → u = u' := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ hμ ϖ S S' u u' he h h'
  apply eq_of_standardHeckeScalar_eq E
  intro i
  rw [(C.hasTameLiftParameter_iff_scalars v hv e hr h1 μ ϖ S u).mp h i, he,
    (C.hasTameLiftParameter_iff_scalars v hv e hr h1 μ ϖ S' u').mp h' i]

end Local

open Langlands.Analysis
open GeneralLinear.Iwasawa (IsUniformizingElement)

variable (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (V : Finset (Global.FinitePlace K))

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "F₀" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "I" => KPSphericalCuspidalFamily n r e V

/-- Agreement of the standard lift scalars with the linear Hecke eigenvalues
implies the covering fibre condition on the support of the compressed trace. -/
theorem tameTraceWeight_parameters (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    let _top := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
    let G := fun w : W => ((σ₀) w).Extension
    let D := fun w : W => C.tameSplit w.val (hv w)
    let _t : ∀ w, TopologicalSpace (G w) := fun w => (D w).topology
    let _ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    ∀ (μ : ∀ w, Measure (G w)) [∀ w, (μ w).IsHaarMeasure]
      (ϖ : ∀ w : W, ((F₀) w)ˣ),
    (∀ w, IsUniformizingElement (ValuativeRel.valuation ((F₀) w)) (ϖ w)) →
    (∀ w, HasKPStandardGenerators ((F₀) w) r (ϖ w)) →
    (∀ (i : I) (w : W) j, standardHeckeScalar (CompletionPadic.padicField w.val) (i.parameters w) j =
      C.tameLiftScalars w.val (hv w) e (μ w) (ϖ w) i.val.1.isoClass j) →
    let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
    let U := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (D w)
    let π := kpL2RightAction ν hν
    ∀ {B : Set (Submodule ℂ (Lp ℂ 2 ν))},
    (∀ X ∈ B, IsIrreducibleSubrepresentation π X) →
    ∀ {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}, (∀ x, T x ∈ kpGenuineL2 ν hν C.ε.val) →
    (∀ w g, g ∈ U w → ∀ x, π (j w g) (T x) = T x) →
    ∀ X, kpDiscreteTraceWeight B T X ≠ 0 → ∀ i : I,
    (X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
      ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν i.val.1 X) ↔
    (fun w : W => C.tameParameter w.val (hv w) hν (μ w) (ϖ w) X) = i.parameters := by
  intro top ν hν hfin G D t ms μ hμ ϖ hϖ hgen hsc j U π B hB T hg hfix X hn i
  have hgcd := (h1 (r+1) (Nat.succ_lt_succ hr) le_rfl).2
  refine (C.tameTraceWeight_lift_iff e V hgcd hv hν μ ϖ hϖ hgen hB hg hfix X hn i.val.1).trans ?_
  have hi (w : W) := (C.hasTameLiftParameter_iff_scalars w.val (hv w) e hr h1
    (μ w) (ϖ w) i.val.1 (i.parameters w)).mpr (hsc i w)
  constructor
  · intro h
    funext w
    exact C.tameLiftParameter_unique w.val (hv w) e hr h1 (μ w) (ϖ w) rfl (h w) (hi w)
  · intro h w
    exact (congrFun h w).symm ▸ hi w

end Langlands.KazhdanPatterson.KPTraceCoverData
