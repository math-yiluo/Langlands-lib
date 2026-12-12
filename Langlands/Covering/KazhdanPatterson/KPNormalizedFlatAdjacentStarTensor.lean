import Langlands.Covering.KazhdanPatterson.KPAdjacentSelectedProduct
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatAdjacentStarSelected

/-! # Selected tensor formula for a normalized adjacent star intertwiner -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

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
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

private abbrev gap (n : ℕ) {r : ℕ} (i j : Fin r) (ν : Fin r → ℂ) : ℂ :=
  n * (ν i - ν j)

private abbrev strip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {χ : Fin r → Fin r → HeckeCharacter K}

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Z" => kpPowerCenterPreimage D c
local notation "T" => kpAdelicTorusPreimage D
local notation "S₀" => kpRationalPowerCenterSubgroup D c σ
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "L" => D.RestrictedLocalCovers
local notation "P" S:arg => kpSelectedCoverPlaces S
set_option quotPrecheck false in
local notation "E₀" q:arg => (D.localCocycle q).Extension
local notation "I(" w ")" => permutationInversions r w⁻¹
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Hs" H:arg => kpAdelicLocalProduct D H
local notation "Q" H:arg => kpStarQuotient D c σ H
local notation "hB[" h "]" => le_trans h (kpAdelicTorusPreimage_le_borelPreimage D)
local notation "avg[" H "," h "," ξ "," m "]" => kpSectionAverage p (Hs H) S₀ hB[h] ξ m

private local instance : TopologicalSpace E := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance (q : FinitePlace K) : MeasurableSpace (FiniteCompletion K q) := borel _
private local instance (B : Subgroup E) : MeasurableSpace (B ⧸ (S₀).subgroupOf B) := borel _

variable
  (ψ : UnitaryAdditiveCharacter (Adeles K))
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (μf : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v))
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

include hOpen hπ hA hσ in
/-- The normalized star value of a selected tensor expansion is the sum of
products of its normalized local continuations, multiplied by the selected
Hecke epsilon factor. The unramified tail is supplied in the chamber of
convergence. -/
def KPNormalizedFlatAdjacentStarTensorStatement : Prop :=
  have := ‹Finite A›;
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  KPFactorizableSectionsProperties D c hOpen hπ hA σ hσ ε →
  IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
  (∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
  (∀ i j, i ≠ j → χ j i = (χ i j)⁻¹) →
  ∀ (i j : Fin r), j.val = i.val + 1 →
  let w := Equiv.swap i j
  let β := (n : ℝ) * (l i - l j)
  ∀ (H H' : ∀ v, Subgroup (D.localCocycle v).Extension),
    IsKPLocalMaximalAbelianFamily D H → IsKPLocalMaximalAbelianFamily D H' →
    Hs H' = (Hs H).map (MulAut.conj (σ (GroupScheme.GeneralLinear.permGL K w))).toMonoidHom →
    ∀ (hc : Z ≤ Hs H) (hc' : Z ≤ Hs H') (hT : Hs H ≤ T) (hT' : Hs H' ≤ T)
      (ξ : Hs H →* ℂˣ) (ξ' : Hs H' →* ℂˣ),
      IsKPStarCharacter D c σ (Hs H) hc ω ξ → IsKPStarCharacter D c σ (Hs H') hc' ω' ξ' →
      (∀ (h : Hs H) (h' : Hs H'),
        (h' : E) = σ (GroupScheme.GeneralLinear.permGL K w) * h *
          (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ → ξ' h' = ξ h) →
      ∀ (m : Measure (Q H)) (m' : Measure (Q H')),
        IsProbabilityMeasure m → IsProbabilityMeasure m' →
        SMulInvariantMeasure (Hs H) (Q H) m → SMulInvariantMeasure (Hs H') (Q H') m' →
        CompactSpace (Q H) → CompactSpace (Q H') →
      ∀ f ∈ Γ ω,
        (∀ ν ∈ strip n l, kpNormalizedFlatSection D N w (flatBorelFamily p f) ν ∈ Γ ω') →
      ∀ (S : Finset (FinitePlace K)),
        (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
          (topologicalData v).multiplicativeConductor ((χ i j).finiteComponent v) = 0) →
      ∀ (dR dR' : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
        (dC dC' : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData),
        (∀ v, IsRealCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dR v)) →
        (∀ v, IsRealCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dR' v)) →
        (∀ v, IsComplexCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dC v)) →
        (∀ v, IsComplexCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dC' v)) →
      ∀ (μloc : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μloc q).IsAddHaarMeasure],
        (∀ q, μloc q (q.val.adicCompletionIntegers K) = 1) →
      ∀ (s : Finset (∀ q : P S, E₀ q.val)) (k : (∀ q : P S, E₀ q.val) → ℂ)
        (e : (∀ q : P S, E₀ q.val) → ∀ q : P S, E₀ q.val → ℂ)
        (Φ : ∀ q, E₀ q → ℂ),
        (∀ q ∉ P S, Φ q 1 = 1) →
        (∀ y : L, avg[H, hT, ξ, m] f (D.coverMap y) =
          (∑ t ∈ s, k t * ∏ q : P S, e t q (y q.val)) * ∏ᶠ q : {q // q ∉ P S}, Φ q.val (y q.val)) →
      ∀ (a : L) (F : (∀ q : P S, E₀ q.val) → ∀ q : P S, V → E₀ q.val → ℂ),
        (∀ t ∈ s, ∀ q : P S, IsKPSelectedLocalContinuation
          (kpSelectedProductHaar S μloc (kpSelectedCoverIndex S q))
          (gap n i j) β (fun z => kpSelectedRootDenominator (χ i j) dR dC z q.val)
          (F t q) (fun x : L => x q.val)
          (fun ν x => kpAdjacentSelectedLocalKernel D hA S ν w a x q (e t q))) →
      ∀ (x : L) (B : ℝ),
        (∀ ν ∈ kpEisensteinConvergenceSet l, B < (gap n i j ν).re →
          borelIntertwiningIntegral U μ w (flatBorelFamily p (avg[H, hT, ξ, m] f) ν) (D.coverMap x) =
            kpPartialSphericalFactor (χ i j) S (gap n i j ν) *
              ∫ y in integralOutside I(w) S,
                kpIntertwiningSelectedFactor D hA (P S) (avg[H, hT, ξ, m] f) ν w a x y
                  ∂(Measure.pi fun _ : I(w) => μ)) →
        ∀ ν ∈ strip n l,
          flatBorelFamily p (avg[H', hT', ξ', m']
            (kpNormalizedFlatSection D N w (flatBorelFamily p f) ν))
            (kpWeylParameter w ν) (D.coverMap x) =
          ((kpSelectedPlaceCovolume K : ℂ)⁻¹ * kpSelectedHeckeEpsilon ψf μf aR aC
            (χ i j) S dR dC (gap n i j ν)) * ∑ t ∈ s, k t * ∏ q : P S, F t q ν (x q.val)

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)

set_option maxHeartbeats 2800000 in
include hN hμ in
theorem IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_adjacent_tensor :
    KPNormalizedFlatAdjacentStarTensorStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ε := ε) (μ := μ) (N := N)
      (ω := ω) (ω' := ω') (l := l) (χ := χ) ψ ψf μf aR aC := by
  intro hdiag hψf hψR hψC hFact hω hl hχ hχinv i j hij w β H H' hH hH' hconj
    hc hc' hT hT' ξ ξ' hξ hξ' htransport m m' hm hm' hmInv hm'Inv hQ hQ' f hf hsec
    S hS dR dR' dC dC' hdR hdR' hdC hdC' μloc hhaar hμloc s k e Φ hΦ hφ a F hF x B htail
  let av := avg[H, hT, ξ, m] f
  let ℒ (ν : V) := ∑ t ∈ s, k t * ∏ q : P S, F t q ν (x q.val)
  have hij' : i < j := Fin.lt_def.mpr (by omega)
  obtain ⟨hℒ, hprod⟩ := kpAdjacentSelectedProduct D hA S μ hμ μloc hμloc i j hij
    (χ i j) dR dC β ((hχ i j hij'.ne).norm_onIdeles hl hij'.ne) hdR hdC s k av e Φ hΦ hφ a F hF x
  have hstrip : strip n l ⊆ {ν | -1 < β + (gap n i j ν).re} := by
    intro ν hν
    have h := hν i j hij'
    change -1 < β + (gap n i j ν).re
    simp only [β, gap, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero, Complex.sub_re]
    linarith
  let C := max B (-β)
  let J (ν : V) : ℂ := (kpSelectedPlaceCovolume K : ℂ) *
    ∫ y in integralOutside I(w) S, kpIntertwiningSelectedFactor D hA (P S) av ν w a x y
      ∂(Measure.pi fun _ : I(w) => μ)
  have hb : (kpSelectedPlaceCovolume K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr kpSelectedPlaceCovolume_pos.ne'
  apply IsKPNormalizedIntertwiningFamily.flatValue_kpSectionAverage_adjacent_selected
    (hN := hN) (hμ := hμ) ψ ψf μf aR aC hdiag hψf hψR hψC
    hFact hω hl hχ hχinv i j hij H H' hH hH' hconj hc hc' hT hT' ξ ξ' hξ hξ' htransport
    m m' hm hm' hmInv hm'Inv hQ hQ' f hf hsec S hS dR dR' dC dC' hdR hdR' hdC hdC'
    (D.coverMap x) C J ℒ (hℒ.mono hstrip)
  intro ν hν hC
  have hνβ : 0 < β + (gap n i j ν).re := by
    have h := (le_max_right B (-β)).trans_lt hC
    linarith
  obtain ⟨J₀, hJ₀, hℒ₀⟩ := hprod ν hνβ
  have hJ : J ν = J₀ := by
    change (kpSelectedPlaceCovolume K : ℂ) * _ = J₀
    rw [hJ₀, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
  refine ⟨?_, by rw [hJ]; exact hℒ₀⟩
  rw [htail ν hν ((le_max_left B (-β)).trans_lt hC), hJ, hJ₀]
  ac_rfl

end Langlands.KazhdanPatterson
