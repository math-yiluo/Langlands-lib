import Langlands.Covering.KazhdanPatterson.KPFiniteSelectedInverse
import Langlands.Covering.KazhdanPatterson.KPStarCompactFinite
import Langlands.Covering.KazhdanPatterson.KPFactorizableSectionsProof
import Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor
import Langlands.Covering.BorelBruhatCosets
import Langlands.Global.Factors.CuspidalPairEisensteinUnfoldingCells

/-! # Tensor factors of a star average with simultaneous local inverses -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson


open Filter Function _root_.MeasureTheory NumberField IsDedekindDomain KTheory
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u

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
local notation "V" => KTheory.NumberFieldPlace K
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

local notation "U" => kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
local notation "Γ" => kpEisensteinSections D₀ c σ hOpen hπ hA hσ

variable (H : ∀ q : KTheory.NumberFieldPlace K, Subgroup ((D₀).localCocycle q).Extension)
variable (hT : kpAdelicLocalProduct D₀ H ≤ kpAdelicTorusPreimage D₀)

local notation "Hs" => kpAdelicLocalProduct D₀ H
local notation "Q" => kpStarQuotient D₀ c σ H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D₀)
local notation "P" S:arg => kpSelectedCoverPlaces S
set_option quotPrecheck false in
local notation "L" => (D₀).RestrictedLocalCovers
local notation "F" => Langlands.Global.FinitePlace K
set_option quotPrecheck false in
local notation "E₀" q:arg => ((D₀).localCocycle q).Extension

open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor.Archimedean
open Langlands.LocalFactor

local notation "M" => kpPowerCenterPreimage D₀ c
local notation "r" => (m + 1)
local notation "Par" => (Fin r → ℂ)
private local instance (t : F) : MeasurableSpace (FiniteCompletion K t) := borel _

include hOpen hπ in
private theorem star_projection_covering : @IsCoveringMap _ _ (D₀).adelicTopology _ p := by
  let := (D₀).adelicTopology
  have : IsTopologicalGroup E := (D₀).adelic_isTopologicalGroup hOpen
  have hloc := kpNumberFieldAdelicProjection_isLocalHomeomorph D₀ hOpen hπ
  have hquot := hloc.isOpenMap.isQuotientMap hloc.continuous
    (kpNumberFieldAdelicProjection_surjective D₀)
  have himage : (p '' ((p).ker : Set E)).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (MonoidHom.mem_ker.mp hx).trans (MonoidHom.mem_ker.mp hy).symm
  have hdisc := hloc.isLocalHomeomorphOn.isDiscrete_of_image himage.isDiscrete
  exact (hquot.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hdisc).isCoveringMap

/-- Interpolate the joint selected factor of a compact-finite star average so that
all terms at each place admit the selected inverse on a single open dense set. -/
def KPStarSelectedInversesStatement : Prop :=
  letI := (D₀).adelicTopology
  letI : MeasurableSpace Q := borel _
  Function.Injective ε → CompactSpace Q → IsKPLocalMaximalAbelianFamily D₀ H →
  ∀ (hcH : M ≤ Hs) (ω : M →* ℂˣ) (ξ : Hs →* ℂˣ) (l : Fin r → ℝ),
    IsKPStarCharacter D₀ c σ Hs hcH ω ξ →
    IsKPEisensteinCharacter D₀ c σ ε ω → IsKPEisensteinExponent D₀ c ω l →
  ∀ (μ : Measure Q), IsProbabilityMeasure μ → SMulInvariantMeasure Hs Q μ →
  ∀ (i j : Fin r), j.val = i.val + 1 →
    let w := Equiv.swap i j
    ∀ (ω' : M →* ℂˣ), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω' →
    ∀ (χ : HeckeCharacter K), IsKPRootPowerHeckeCharacter D₀ c ω i j χ →
      IsKPRootPowerHeckeCharacter D₀ c ω' i j χ⁻¹ →
    ∀ (dC : {v : NumberField.InfinitePlace K // v.IsComplex} → ComplexCharacterData),
      (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) →
    ∀ (S : Finset F) (μloc : ∀ t : S, Measure (FiniteCompletion K t.val))
      [∀ t, (μloc t).IsAddHaarMeasure], (∀ t, μloc t (t.val.adicCompletionIntegers K) = 1) →
    ∀ (a : L), (D₀).coverMap a = (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ →
    ∀ f ∈ Γ ω, IsInfiniteCompactFinite p f →
      let av := kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D₀ c σ) hB ξ μ f
      let T := P S
      let dR := fun v : {v : NumberField.InfinitePlace K // v.IsReal} =>
        realCompletionCharacterData v.property (χ.infiniteComponent v.val)
      ∀ (φ : (∀ q : T, E₀ q.val) → ℂ) (Φ : ∀ q, E₀ q → ℂ),
        (∀ q ∉ T, Φ q 1 = 1) →
        (∀ z : L, av ((D₀).coverMap z) =
          φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ T}, Φ q.val (z q.val)) →
      ∃ (grid : Finset (∀ q : T, E₀ q.val))
        (e : (∀ q : T, E₀ q.val) → ∀ q : T, E₀ q.val → ℂ),
        (∀ y, φ y = ∑ t ∈ grid, φ t * ∏ q : T, e t q (y q)) ∧
        ∀ q : T, ∃ W : Set Par, IsOpen W ∧ Dense W ∧ ∀ t,
          IsKPSelectedLocalInverse D₀ hA S μloc i j a ((n : ℝ) * (l i - l j)) q
            (fun z => kpSelectedRootDenominator χ dR dC z q.val)
            (fun z => kpSelectedRootDenominator χ⁻¹ (fun u => (dR u).inverse)
              (fun u => (dC u).inverse) z q.val)
            (kpSelectedLocalInverseScale n χ q.val) W (e t q)


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem kpStarSelectedInverses :
    KPStarSelectedInversesStatement hζ c hc ρ hJ s hs hcoeff hTor hOpen hπ ε H hT := by
  let : TopologicalSpace E := (D₀).adelicTopology
  let : IsTopologicalGroup E := (D₀).adelic_isTopologicalGroup hOpen
  let : MeasurableSpace Q := borel _
  intro hε hQ hH hcH ω ξ l hξ hω hl μ hμ hinv i j hij
  obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin m, i = k.castSucc ∧ j = k.succ := by
    refine ⟨⟨i.val, by omega⟩, rfl, Fin.ext hij⟩
  intro w ω' hconj χ hχ hχ' dC hdC S μloc hloc hmass a ha f hf hfin av T dR φ Φ hΦ hfac
  let := hμ
  have hfinite : IsFiniteMeasure μ := inferInstance
  have hrep : p ((D₀).coverMap a) = (permutation r (Adeles K) w)⁻¹ := by
    rw [ha, map_inv, hσ, permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation]
  obtain ⟨grid, e, he, hgrid⟩ := kpSectionAverageSelectedTensor D₀ hOpen hπ c hA σ hσ H hT ξ μ
    (inferInstance : Finite (rootsOfUnity n K)) hQ hfinite hinv hH hcH ω hξ f hf hfin T φ Φ hΦ hfac
  refine ⟨grid, fun t q => e q (t q), hgrid, ?_⟩
  rintro ⟨v | v, hv⟩
  · have hv' : v ∈ S := Finset.inl_mem_disjSum.mp hv
    obtain ⟨equiv, heq⟩ := (kpFactorizableSectionsStatement_holds K n hζ r c hc ρ J hJ s hs
      hcoeff hTor hOpen hπ ε hε ω hω H hH hcH hT ξ hξ μ hμ hinv).2.1
    have hav := (equiv ⟨f, hf⟩).property
    rw [heq] at hav
    have hlocal := kpFiniteSelectedInverse hζ c hc ρ hJ s hs v k hcoeff hOpen hπ hσ hε hω
      hH hξ ω' hconj l hl χ hχ hχ' S hv' μloc (hmass ⟨v, hv'⟩) a hrep av hav φ Φ hΦ hfac
    exact ⟨Set.univ, isOpen_univ, dense_univ, fun t => hlocal _ (he ⟨.inl v, hv⟩ (t ⟨.inl v, hv⟩))⟩
  · obtain ⟨hav, hgen, havfin⟩ := kpStarCompactFinite D₀ hOpen hπ c hA σ hσ H hT ξ μ hQ
      hfinite hinv hH hcH ω ε hω hξ f hf hfin
    have hp := star_projection_covering hζ c hc ρ hJ s hs hOpen hπ
    obtain ⟨W, ho, hd, hlocal⟩ := kpArchimedeanSelectedInverse hζ c hc ρ hJ s hs hA hcoeff U hp
      (i := k.castSucc) (j := k.succ) rfl ε hε ω hω.1 l hl χ hχ dC hdC S μloc a hrep
      av φ Φ hav hgen havfin hΦ hfac v
    exact ⟨W, ho, hd, fun t => hlocal _ (he ⟨.inr v, hv⟩ (t ⟨.inr v, hv⟩))⟩

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
