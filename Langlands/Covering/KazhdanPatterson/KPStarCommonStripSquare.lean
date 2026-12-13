import Langlands.Covering.KazhdanPatterson.KPStarSelectedSquare
import Langlands.Covering.KazhdanPatterson.KPSectionAverageCommonPlaces
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCompositionContinuity
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningFamilyLaws
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.Factors.CuspidalPairPoleAdditiveInputs
import Langlands.Global.Factors.HeckeConductorSupport
import Langlands.Global.RankinSelberg.RectangleTateCore

/-! # The common-strip square from simultaneous star averages -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson
open Filter _root_.MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.SeveralComplex Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global
open Langlands.Global.CompletionPadic Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean Langlands.LocalFactor.PadicAbelian
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open Function IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open scoped Classical RestrictedProduct
set_option synthInstance.maxSize 256
attribute [local instance] trivialCoefficientAction

universe u


open Langlands.Global.RankinSelbergGlobal.RectangleTate
attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable
  completionLocallyCompact

private theorem denseSimultaneous {X V I : Type*} [TopologicalSpace V] [BaireSpace V]
    [Countable I] (C : I → X → Prop) (A : V → X → Prop)
    (h : ∀ x, ∃ i, C i x ∧ ∃ U : Set V, IsOpen U ∧ Dense U ∧ ∀ ν ∈ U, ∀ y, C i y → A ν y) :
    ∃ U : Set V, Dense U ∧ ∀ ν ∈ U, ∀ x, A ν x := by
  let J := {i : I // ∃ U : Set V, IsOpen U ∧ Dense U ∧ ∀ ν ∈ U, ∀ y, C i y → A ν y}
  choose U ho hd hU using fun j : J => j.property
  refine ⟨⋂ j, U j, dense_iInter_of_isOpen ho hd, ?_⟩
  intro ν hν x
  obtain ⟨i, hi, hUi⟩ := h x
  exact hU ⟨i, hUi⟩ ν (Set.mem_iInter.mp hν _) x hi

private theorem standardComponents (K : Type u) [Field K] [NumberField K] :
    let ψ := standardGlobalAdditiveCharacter K
    ∃ ψf : ∀ v : FinitePlace K, @UnitaryAdditiveCharacter (padicField v).Carrier _
        (topologicalData v).topology,
      (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) ∧
      (∀ v, Nonempty (SelfDualHaar (topologicalData v) (ψf v))) ∧
      ∃ S : Finset (FinitePlace K), ∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 := by
  let ψ := standardGlobalAdditiveCharacter K
  have hψ : ∃ x : Adeles K, ψ x ≠ 1 := by
    by_contra! h
    exact ψ.nontrivial (DFunLike.ext _ _ h)
  have hdiag := standardGlobalAdditiveCharacter_diagonal K
  choose ψf hf hμ using (heckeGlobalFunctionalEquation_proof K 1 ψ hψ hdiag).1.1
  exact ⟨ψf, hf, hμ, HeckeFunctionalEquation.exists_finset_additiveConductor_eq_zero ψ hdiag ψf hf
    (fun _ => 1) (fun v => standardGlobalAdditiveCharacter_isRealComponent K v.1 v.2)
    (fun _ => 1) (fun v => standardGlobalAdditiveCharacter_isComplexComponent K v.1 v.2)⟩

variable {K : Type u} [Field K] [NumberField K] in
private def kpSelectedIntegerCompacts (v : FinitePlace K) :
    TopologicalSpace.PositiveCompacts (FiniteCompletion K v) :=
  ⟨⟨v.adicCompletionIntegers K, isCompact_adicCompletionIntegers K v⟩, by
    change (interior (v.adicCompletionIntegers K : Set (FiniteCompletion K v))).Nonempty
    have hopen : IsOpen (v.adicCompletionIntegers K : Set (FiniteCompletion K v)) :=
      Valued.isOpen_valuationSubring (FiniteCompletion K v)
    rw [hopen.interior_eq]
    exact ⟨0, zero_mem _⟩⟩

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K q)))
  (ρ : ∀ q : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K q)).ker →* rootsOfUnity n K)
  {J : ∀ q : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin ((m + 1) + 1)) (placeCompletion K q))}
  (hJ : ∀ q ∈ kpNumberFieldTamePlaces (K := K) n,
    J q = integralSpecialLinear ((m + 1) + 1) (kpNumberFieldIntegralRings q))
  (s : ∀ q : KTheory.NumberFieldPlace K, J q →* (steinbergPushoutCocycle (hc q) (ρ q)).Extension)
  (hs : ∀ q (x : J q), (s q x).right = x.val)
  (hcoeff : ∀ (q : KTheory.NumberFieldPlace K) (α : TypeARoot ((m + 1) + 1))
    (a b : (placeCompletion K q)ˣ),
    ρ q (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ q a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection (m + 1) K))

set_option hygiene false in
local notation "D₀" =>
  kpNumberFieldAdelicCocycleData (K := K) (n := n) (r := m + 1) hζ c hc ρ (J := J) hJ s hs
local notation "σ" => kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "hσ" => kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
local notation "p" => kpNumberFieldAdelicProjection D₀
set_option quotPrecheck false in
local notation "E" => (D₀).cocycle.Extension
set_option quotPrecheck false in
local notation "hA" => (fun b : rootsOfUnity n K =>
  Subtype.ext ((mem_rootsOfUnity n (b : Kˣ)).mp b.property))

variable [∀ q, TopologicalSpace ((D₀).localCocycle q).Extension]
  [∀ q, IsTopologicalGroup ((D₀).localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen ((D₀).liftedLevel q : Set ((D₀).localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection ((D₀).localCocycle q)))
  (ε : rootsOfUnity n K →* ℂˣ)

local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

local notation "P" S:arg => kpSelectedCoverPlaces S
set_option quotPrecheck false in
local notation "L" => (D₀).RestrictedLocalCovers
local notation "F" => Langlands.Global.FinitePlace K
set_option quotPrecheck false in
local notation "E₀" q:arg => ((D₀).localCocycle q).Extension
local notation "r" => (m + 1)


local notation "S₀" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "T" => kpAdelicTorusPreimage D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "Hs" H:arg => kpAdelicLocalProduct D₀ H
local notation "Q" H:arg => kpStarQuotient D₀ c σ H
local notation "hB[" h "]" => le_trans h (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "avg[" H "," h "," ξ "," m "]" => kpSectionAverage p (Hs H) S₀ hB[h] ξ m

private local instance : MeasurableSpace (Adeles K) := borel _

private abbrev strip (n : ℕ) {rank : ℕ} (l : Fin rank → ℝ) : Set (Fin rank → ℂ) :=
  {ν | ∀ k m : Fin rank, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

variable
  (μ : Measure (Adeles K)) (N : Equiv.Perm (Fin (m + 1)) → (E → ℂ) → E → ℂ)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2500000 in
/-- The selected square for an infinite compact-finite section implies the actual
operator identity at every point of the common strip, given conjugate star data
and section membership in each direction. -/
def KPStarCommonStripSquareStatement : Prop :=
  letI := (D₀).adelicTopology
  Function.Injective ε → 2 ≤ r → IsCovolumeOneAdeleHaar μ →
  IsKPNormalizedIntertwiningFamily D₀ c hOpen hπ hA σ hσ ε μ N →
  ∀ (ω : Z →* ℂˣ) (l : Fin r → ℝ) (χ : Fin r → Fin r → HeckeCharacter K),
  IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
  (∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j)) →
  (∀ i j, i ≠ j → χ j i = (χ i j)⁻¹) →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  let w := Equiv.swap i j
  let ω' := kpEisensteinWeylCharacter D₀ c σ hσ w ω
  let l' := fun k => l (w⁻¹ k)
  let nt := fun f ν => kpNormalizedFlatSection D₀ N w (flatBorelFamily p f) ν
  (∀ f ∈ Γ ω', ∀ η ∈ strip n l', nt f η ∈ Γ ω) →
  ∀ (H H' : ∀ v, Subgroup ((D₀).localCocycle v).Extension),
    IsKPLocalMaximalAbelianFamily D₀ H → IsKPLocalMaximalAbelianFamily D₀ H' →
    Hs H' = (Hs H).map (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom →
    ∀ (hcH : Z ≤ Hs H) (hcH' : Z ≤ Hs H') (_hT : Hs H ≤ T) (_hT' : Hs H' ≤ T)
      (ξ : Hs H →* ℂˣ) (ξ' : Hs H' →* ℂˣ),
      IsKPStarCharacter D₀ c σ (Hs H) hcH ω ξ → IsKPStarCharacter D₀ c σ (Hs H') hcH' ω' ξ' →
      (∀ (h : Hs H) (h' : Hs H'),
        (h' : E) = σ (GroupScheme.GeneralLinear.permGL K w) * h *
          (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ξ' h' = ξ h) →
      letI : MeasurableSpace (Q H) := borel _
      letI : MeasurableSpace (Q H') := borel _
      ∀ (m₀ : Measure (Q H)) (m' : Measure (Q H')),
        IsProbabilityMeasure m₀ → IsProbabilityMeasure m' →
        SMulInvariantMeasure (Hs H) (Q H) m₀ → SMulInvariantMeasure (Hs H') (Q H') m' →
        CompactSpace (Q H) → CompactSpace (Q H') →
      ∀ f ∈ Γ ω, IsInfiniteCompactFinite p f → (∀ ν ∈ strip n l, nt f ν ∈ Γ ω') →
      ∀ ν ∈ strip n l, kpWeylParameter w ν ∈ strip n l' →
        N w (N w (flatBorelFamily p f ν)) = flatBorelFamily p f ν

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
theorem kpStarCommonStripSquare : KPStarCommonStripSquareStatement
    hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N := by
  let : TopologicalSpace E := (D₀).adelicTopology
  intro hε hr hμ hN ω l χ hω hl hχ hχinv i j hij w ω' l' nt hback
    H H' hH hH' hconj hcH hcH' hT hT' ξ ξ' hξ hξ' htransport
  let : MeasurableSpace (Q H) := borel _
  let : MeasurableSpace (Q H') := borel _
  intro m₀ m' hm hm' hmInv hm'Inv hQ hQ' f hf hfin hsec ν hν hη
  let ψ := standardGlobalAdditiveCharacter K
  obtain ⟨ψf, hψf, hμf, hsupp⟩ := standardComponents K
  let μf := fun v => Classical.choice (hμf v)
  obtain ⟨R, hper⟩ := (D₀).exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel
    hf.1.2.2.1
  obtain ⟨a, ha⟩ := (D₀).coverMap_surjective (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹
  let C := fun (S : Finset F) (x : L) => ∀ q ∉ P S, x q ∈ (D₀).liftedLevel q
  let av := avg[H, hT, ξ, m₀]
  let A := fun z (x : L) => z ∈ strip n l → kpWeylParameter w z ∈ strip n l' →
    av (nt (nt f z) (kpWeylParameter w z)) ((D₀).coverMap x) = av f ((D₀).coverMap x)
  let : Countable F := finitePlace_countable K
  have hlocal (x : L) : ∃ S, C S x ∧ ∃ U : Set (Fin r → ℂ), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, ∀ y, C S y → A z y := by
    obtain ⟨S, hsub, hS, htail⟩ := kpSectionAverageCommonPlaces D₀ hOpen H H' hH hH' ξ ξ'
      hξ.1 hξ'.1 (χ i j) ψf hsupp R a x
    let μloc (v : S) := Measure.addHaarMeasure (kpSelectedIntegerCompacts v.val)
    let : ∀ v, (μloc v).IsAddHaarMeasure := fun v =>
      inferInstanceAs (Measure.addHaarMeasure (kpSelectedIntegerCompacts v.val)).IsAddHaarMeasure
    have hμloc (v : S) : μloc v (v.val.adicCompletionIntegers K) = 1 :=
      Measure.addHaarMeasure_self (K₀ := kpSelectedIntegerCompacts v.val)
    obtain ⟨U, ho, hd, he⟩ := kpStarSelectedSquare hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N
      ψ ψf (fun _ => 1) (fun _ => 1) hε hr hμ hN (standardGlobalAdditiveCharacter_diagonal K)
      hψf (fun v => standardGlobalAdditiveCharacter_isRealComponent K v.1 v.2)
      (fun v => standardGlobalAdditiveCharacter_isComplexComponent K v.1 v.2) μf
      ω l χ hω hl hχ hχinv i j hij hback H H' hH hH' hconj hcH hcH' hT hT' ξ ξ' hξ hξ' htransport
      m₀ m' hm hm' hmInv hm'Inv hQ hQ' f hf hfin hsec R hper S hS μloc hμloc hsub
      (fun q hq => ⟨(htail q hq).1, (htail q hq).2.1⟩) a ha (fun q hq => (htail q hq).2.2.1)
    exact ⟨S, fun q hq => (htail q hq).2.2.2, U, ho, hd,
      fun z hz y hy h1 h2 => he z hz h1 h2 y hy⟩
  obtain ⟨U, hd, he⟩ := denseSimultaneous C A hlocal
  obtain ⟨e, heval⟩ := (kpFactorizableSectionsStatement_holds K n hζ r c hc ρ J hJ s hs hcoeff hTor
    hOpen hπ ε hε ω hω H hH hcH hT ξ hξ m₀ hm hmInv).2.1
  have hsquare (z : Fin r → ℂ) (hz : z ∈ U) (h1 : z ∈ strip n l)
      (h2 : kpWeylParameter w z ∈ strip n l') : nt (nt f z) (kpWeylParameter w z) = f := by
    let t : Γ ω := ⟨_, hback _ (hsec z h1) _ h2⟩
    have ht : t = (⟨f, hf⟩ : Γ ω) := by
      apply e.injective
      apply Subtype.ext
      rw [heval, heval]
      funext g
      obtain ⟨x, rfl⟩ := (D₀).coverMap_surjective g
      exact he z hz x h1 h2
    exact congrArg Subtype.val ht
  have hωw := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ w ω ω').mpr rfl
  have hss : w * w = 1 := Equiv.swap_mul_self i j
  have hone (z : Fin r → ℂ) (hz : z ∈ strip n l) :
      N (w * w) (flatBorelFamily p f z) = flatBorelFamily p f z := by
    rw [hss]
    exact hN.one_flatValue hω hl (fun k t hkt => ⟨_, hχ k t hkt.ne⟩) hf
      (isFlatBorelFamily_flatBorelFamily p f) hz
  choose Λ hΛ using fun k t => HeckeCharacter.exists_isCompletedLFunction (χ k t)
  have hcoc := hN.flatValueCocycleAt_of_dense hμ hω hl hχ hχinv (Λ := Λ) (fun k t _ => hΛ k t)
    w w hωw hf (isFlatBorelFamily_flatBorelFamily p f) hsec hd
  have hcomp (z : Fin r → ℂ) (h1 : z ∈ strip n l) (h2 : kpWeylParameter w z ∈ strip n l')
      (hz : z ∈ U) : N (w * w) (flatBorelFamily p f z) = N w (N w (flatBorelFamily p f z)) := by
    have h := congrArg (fun t => flatBorelFamily p t (kpWeylParameter w (kpWeylParameter w z)))
      (hsquare z hz h1 h2)
    dsimp only [nt] at h
    rw [flatBorelFamily_kpNormalizedFlatSection, flatBorelFamily_kpNormalizedFlatSection,
      ← kpWeylParameter_mul, hss] at h
    exact (hone z h1).trans h.symm
  exact (hcoc (fun z hz => hcomp z hz.1.1 hz.1.2 hz.2) (ν := ν) ⟨hν, hη⟩).2.symm.trans (hone ν hν)

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
