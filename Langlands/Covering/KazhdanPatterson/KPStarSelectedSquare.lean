import Langlands.Covering.KazhdanPatterson.KPStarSelectedTensorValue
import Langlands.Covering.KazhdanPatterson.KPHeckePairedEpsilon
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCompactTranslation
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningScalarCocycle

/-! # Squaring an adjacent operator on a compact-finite star average -/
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


private theorem reverseStarConjugation {G : Type*} [Group G] {g : G} (hg : g⁻¹ = g)
    {B B' : Subgroup G} (he : B' = B.map (MulAut.conj g).toMonoidHom)
    {ξ : B →* ℂˣ} {ξ' : B' →* ℂˣ}
    (ht : ∀ (h : B) (h' : B'), (h' : G) = g * h * g⁻¹ → ξ' h' = ξ h) :
    B = B'.map (MulAut.conj g).toMonoidHom ∧
      ∀ (h' : B') (h : B), (h : G) = g * h' * g⁻¹ → ξ h = ξ' h' := by
  have hsq (x : G) : g * (g * x * g⁻¹) * g⁻¹ = x := by
    have hgg : g * g = 1 := by
      conv_lhs => lhs; rw [← hg]
      exact inv_mul_cancel g
    rw [← mul_assoc, ← mul_assoc, hgg, one_mul, mul_assoc, hg, hgg, mul_one]
  constructor
  · rw [he]
    ext x
    constructor
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, hsq x⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change g * (g * y * g⁻¹) * g⁻¹ ∈ B
      rwa [hsq]
  · intro h' h hh
    exact (ht h h' (by rw [hh, hsq])).symm

private theorem gapBounds {rank n : ℕ} (i j : Fin rank)
    (l : Fin rank → ℝ) (ν : Fin rank → ℂ)
    (h : (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1)
    (h' : (n : ℝ) * ((l i + (ν i).re) - (l j + (ν j).re)) < 1) :
    -1 < (n : ℝ) * (l i - l j) + ((n : ℂ) * (ν i - ν j)).re ∧
    (n : ℝ) * (l i - l j) + ((n : ℂ) * (ν i - ν j)).re < 1 := by
  simp only [Complex.mul_re, Complex.natCast_re, Complex.sub_re, Complex.natCast_im,
    zero_mul, sub_zero]
  constructor <;> linarith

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
private local instance (t : F) : MeasurableSpace (FiniteCompletion K t) := borel _

local notation "S₀" => kpRationalPowerCenterSubgroup D₀ c σ
local notation "T" => kpAdelicTorusPreimage D₀
local notation "Z" => kpPowerCenterPreimage D₀ c
local notation "Hs" H:arg => kpAdelicLocalProduct D₀ H
local notation "Q" H:arg => kpStarQuotient D₀ c σ H
local notation "hB[" h "]" => le_trans h (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "avg[" H "," h "," ξ "," m "]" => kpSectionAverage p (Hs H) S₀ hB[h] ξ m

private local instance : MeasurableSpace (Adeles K) := borel _

private abbrev gap (n : ℕ) {rank : ℕ} (i j : Fin rank) (ν : Fin rank → ℂ) : ℂ :=
  n * (ν i - ν j)

private abbrev strip (n : ℕ) {rank : ℕ} (l : Fin rank → ℝ) : Set (Fin rank → ℂ) :=
  {ν | ∀ k m : Fin rank, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

variable
  (μ : Measure (Adeles K)) (N : Equiv.Perm (Fin (m + 1)) → (E → ℂ) → E → ℂ)
  (ψ : UnitaryAdditiveCharacter (Adeles K))
  (ψf : ∀ v : FinitePlace K,
    @UnitaryAdditiveCharacter (padicField v).Carrier _ (topologicalData v).topology)
  (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
  (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2500000 in
/-- The two successive untwisted normalized sections recover the initial star
average at representatives unramified outside the selection, on a dense open
set intersected with both strips. -/
def KPStarSelectedSquareStatement : Prop :=
  letI := (D₀).adelicTopology
  Function.Injective ε → 2 ≤ r → IsCovolumeOneAdeleHaar μ →
  IsKPNormalizedIntertwiningFamily D₀ c hOpen hπ hA σ hσ ε μ N →
  (∀ x : K, ψ (diagonal K x) = 1) →
  (∀ v, IsFiniteAdditiveComponent ψ v (ψf v)) →
  (∀ v, IsRealAdditiveComponent ψ v.1 v.2 (aR v)) →
  (∀ v, IsComplexAdditiveComponent ψ v.1 v.2 (aC v)) →
  ∀ _μf : ∀ v : FinitePlace K, SelfDualHaar (topologicalData v) (ψf v),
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
    ∀ (hcH : Z ≤ Hs H) (hcH' : Z ≤ Hs H') (hT : Hs H ≤ T) (_hT' : Hs H' ≤ T)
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
      ∀ R : Finset (KTheory.NumberFieldPlace K),
        (∀ k ∈ (D₀).liftedLevelAway (R : Set _), ∀ g, f (g * k) = f g) →
      ∀ (S : Finset (FinitePlace K)),
        (∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
          (topologicalData v).multiplicativeConductor ((χ i j).finiteComponent v) = 0) →
      ∀ (μloc : ∀ q : S, Measure (FiniteCompletion K q.val)) [∀ q, (μloc q).IsAddHaarMeasure],
        (∀ q, μloc q (q.val.adicCompletionIntegers K) = 1) →
        R ⊆ P S →
        (∀ q ∉ P S, KPSectionAverageTailConditions D₀ H ξ q ∧
          KPSectionAverageTailConditions D₀ H' ξ' q) →
      ∀ a : L, (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
        (∀ q ∉ P S, a q ∈ (D₀).liftedLevel q) →
      ∃ U : Set (Fin r → ℂ), IsOpen U ∧ Dense U ∧
        ∀ ν ∈ U, ν ∈ strip n l → kpWeylParameter w ν ∈ strip n l' →
        ∀ x : L, (∀ q ∉ P S, x q ∈ (D₀).liftedLevel q) →
          avg[H, hT, ξ, m₀] (nt (nt f ν) (kpWeylParameter w ν)) ((D₀).coverMap x) =
            avg[H, hT, ξ, m₀] f ((D₀).coverMap x)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
theorem kpStarSelectedSquare : KPStarSelectedSquareStatement
    hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N ψ ψf aR aC := by
  let : TopologicalSpace E := (D₀).adelicTopology
  intro hε hr hμ hN hdiag hψf hψR hψC μf ω l χ hω hl hχ hχinv i j hij w ω' l' nt hback
    H H' hH hH' hconj hcH hcH' hT hT' ξ ξ' hξ hξ' htransport
  let : MeasurableSpace (Q H) := borel _
  let : MeasurableSpace (Q H') := borel _
  intro m₀ m' hm hm' hmInv hm'Inv hQ hQ' f hf hfin hsec R hper S hS μloc hhaar hμloc hsub
    htail a ha hlevel
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  have hw : w⁻¹ = w := Equiv.symm_swap i j
  have hwi : w⁻¹ i = j := by rw [hw]; exact Equiv.swap_apply_left i j
  have hwj : w⁻¹ j = i := by rw [hw]; exact Equiv.swap_apply_right i j
  have hσw : (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ = σ (GroupScheme.GeneralLinear.permGL K w) := by
    rw [← kpEisensteinWeylLift_apply D₀ σ, ← map_inv, hw]
  obtain ⟨hconj', htransport'⟩ := reverseStarConjugation hσw hconj htransport
  have hωw := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D₀ c σ hσ w ω ω').mpr rfl
  have hω' := IsKPEisensteinCharacter.weyl D₀ c σ hσ hOpen hω w
  have hl' := IsKPEisensteinExponent.weyl D₀ c σ hσ hl w
  let χ' := fun k t => χ (w⁻¹ k) (w⁻¹ t)
  have hχ' : ∀ k t, k ≠ t → IsKPRootPowerHeckeCharacter D₀ c ω' k t (χ' k t) :=
    fun _ _ h => isKPRootPowerHeckeCharacter_weyl_pullback hσ hχ w h
  have hχinv' : ∀ k t, k ≠ t → χ' t k = (χ' k t)⁻¹ :=
    fun k t h => hχinv _ _ ((w⁻¹).injective.ne h)
  have hrev : χ' i j = (χ i j)⁻¹ := by unfold χ'; rw [hwi, hwj, hχinv i j hlt.ne]
  let dR := fun v : {v : InfinitePlace K // v.IsReal} =>
    realCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)
  let dC := fun v : {v : InfinitePlace K // v.IsComplex} =>
    complexCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)
  let dR' := fun v => (dR v).inverse
  let dC' := fun v => (dC v).inverse
  have hdR : ∀ v, IsRealCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dR v) :=
    fun v => isRealCharacterPresentation_realCompletionCharacterData v.2 _
  have hdC : ∀ v, IsComplexCharacterPresentation v.2 ((χ i j).infiniteComponent v.1) (dC v) :=
    fun v => isComplexCharacterPresentation_complexCompletionCharacterData v.2 _
  have hdR' : ∀ v, IsRealCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dR' v) := by
    intro v z
    rw [HeckeCharacter.infiniteComponent_inv, show dR' v = (dR v).inverse from rfl,
      RealCharacterData.inverse_character]
    exact congrArg Inv.inv (hdR v z)
  have hdC' : ∀ v, IsComplexCharacterPresentation v.2 ((χ i j)⁻¹.infiniteComponent v.1) (dC' v) := by
    intro v z
    rw [HeckeCharacter.infiniteComponent_inv, show dC' v = (dC v).inverse from rfl,
      ComplexCharacterData.inverse_character]
    exact congrArg Inv.inv (hdC v z)
  have hS' : ∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 ∧
      (topologicalData v).multiplicativeConductor ((χ' i j).finiteComponent v) = 0 := by
    intro v hv
    refine ⟨(hS v hv).1, ?_⟩
    rw [hrev, HeckeCharacter.finiteComponent_inv, multiplicativeConductor_inv_eq]
    exact (hS v hv).2
  have hval := kpStarSelectedTensorValue hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε μ N ψ ψf μf aR aC
    hε hr hμ hN hdiag hψf hψR hψC
  obtain ⟨φ, Φ, hΦ, hfac, hfirst⟩ := hval ω ω' l χ hω hl hχ hχinv i j hij
    H H' hH hH' hconj hcH hcH' hT hT' ξ ξ' hξ hξ' htransport m₀ m' hm hm' hmInv hm'Inv hQ hQ'
    f hf hsec S hS dR dR' dC dC' hdR hdR' hdC hdC' μloc hμloc (fun q hq => (htail q hq).1)
    (fun q hq => rightInvariant_localEmbedding_of_liftedLevelAway D₀ R hper q (fun h => hq (hsub h)))
  have hgrid := kpStarSelectedInverses hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε H hT
    hε hQ hH hcH ω ξ l hξ hω hl m₀ hm hmInv i j hij ω' hωw (χ i j) (hχ i j hlt.ne)
    (hrev ▸ hχ' i j hlt.ne) dC hdC S μloc hμloc a ha f hf hfin φ Φ
    (fun q hq => hΦ q hq 1 (one_mem _)) hfac
  have htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n :=
    fun v hv => (htail _ (mt Finset.inl_mem_disjSum.mp hv)).1.1
  let β := (n : ℝ) * (l i - l j)
  obtain ⟨W, ho, hd, heval⟩ := kpSelectedTensorSquare D₀ hA S μloc i j htame (χ i j) a β
    (fun q z => kpSelectedRootDenominator (χ i j) dR dC z q.val)
    (fun q z => kpSelectedRootDenominator (χ i j)⁻¹ dR' dC' z q.val)
    (avg[H, hT, ξ, m₀] f) φ Φ hΦ hfac hgrid
  refine ⟨W, ho, hd, ?_⟩
  intro ν hW hν hη
  let η := kpWeylParameter w ν
  have hi : η i = ν j := congrArg ν hwi
  have hj : η j = ν i := congrArg ν hwj
  have hli : l' i = l j := congrArg l hwi
  have hlj : l' j = l i := congrArg l hwj
  have hβ : (n : ℝ) * (l' i - l' j) = -β := by rw [hli, hlj, ← neg_sub, mul_neg]
  have hgap : gap n i j η = -gap n i j ν := by unfold gap; rw [hi, hj, ← neg_sub, mul_neg]
  have hh : (n : ℝ) * ((l' j + (η j).re) - (l' i + (η i).re)) < 1 := hη i j hlt
  rw [hi, hj, hli, hlj] at hh
  obtain ⟨hlo, hhi⟩ := gapBounds i j l ν (hν i j hlt) hh
  have hscalar := kpHeckePairedEpsilon ψf μf aR aC ψ hdiag hψf hψR hψC (χ i j) S hS
    dR dR' dC dC' hdR hdR' hdC hdC' (gap n i j ν)
  let f' := nt f ν
  choose Λ hΛ using fun k t => HeckeCharacter.exists_isCompletedLFunction (χ k t)
  have hper' := (kpNormalizedFlatCompactTranslation (D := D₀) (χ := χ) (Λ := Λ) hμ hN hω hl
    hχ hχinv (fun k t _ => hΛ k t) f hf w ν hν).2 (R : Set _)
  have hf' : ∀ k ∈ (D₀).liftedLevelAway (R : Set _), ∀ g, f' (g * k) = f' g :=
    fun k hk => hper' k hk (hper k hk)
  obtain ⟨φ', Φ', hΦ', hfac', hsecond⟩ := hval ω' ω l' χ' hω' hl' hχ' hχinv' i j hij
    H' H hH' hH hconj' hcH' hcH hT' hT ξ' ξ hξ' hξ htransport' m' m₀ hm' hm hm'Inv hmInv hQ' hQ
    f' (hsec ν hν) (hback f' (hsec ν hν)) S hS' dR' dR dC' dC
    (by rw [hrev]; exact hdR') (by rw [hrev, ← hχinv i j hlt.ne, ← hχinv j i hlt.ne.symm]; exact hdR)
    (by rw [hrev]; exact hdC') (by rw [hrev, ← hχinv i j hlt.ne, ← hχinv j i hlt.ne.symm]; exact hdC)
    μloc hμloc (fun q hq => (htail q hq).2)
    (fun q hq => rightInvariant_localEmbedding_of_liftedLevelAway D₀ R hf' q (fun h => hq (hsub h)))
  have ha' : (D₀).coverMap a⁻¹ = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ := by
    rw [map_inv, ha, inv_inv, hσw]
  have hsecond' := hsecond a⁻¹ ha' (fun q hq => inv_mem (hlevel q hq)) η hη
  rw [hrev, hβ] at hsecond'
  exact heval ν hW hlo hhi (kpSelectedHeckeEpsilon ψf μf aR aC (χ i j) S dR dC (gap n i j ν))
    (kpSelectedHeckeEpsilon ψf μf aR aC (χ i j)⁻¹ S dR' dC' (gap n i j η)) (by rw [hgap]; exact hscalar)
    (avg[H', hT', ξ', m'] f') (avg[H, hT, ξ, m₀] (nt f' η)) φ' Φ'
    (fun q hq => hΦ' q hq 1 (one_mem _)) hfac' (hfirst a ha hlevel ν hν) hsecond'

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
