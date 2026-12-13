import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerInfiniteFactorStatement
import Langlands.Covering.KazhdanPatterson.KPComplexInducingParameters
import Langlands.Covering.KazhdanPatterson.KPTranslatedResidueComparison
import Langlands.Covering.KazhdanPatterson.KPComplexKFiniteJacquetNonzero
import Langlands.Covering.KazhdanPatterson.KPComplexEisensteinReplacement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueSphericalLift
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeriesBasicProperties

/-! # Replacing the infinite factor of a spherical exceptional Whittaker coefficient -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical Manifold

attribute [local instance] trivialCoefficientAction

universe u

section Replacement

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r + 1)) (rootsOfUnity n K))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Place" => NumberField.InfinitePlace K
local notation "P" => (Fin (r + 1) → ℂ)
local notation "G" => GeneralLinear (r + 1) ℂ
local notation "Z" => HeightOneSpectrum (𝓞 K)

private theorem split_level_argument {j : KPComplexPlaceLiftFamily D}
    (hj : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) (r + 1)
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (X : Finset Z) (e : E) (he : ∀ v ∈ X, D.placeCoordinate (.inl v) e = 1)
    (he' : ∀ v : Z, v ∉ X → D.placeCoordinate (.inl v) e ∈
      adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
        (r + 1) (.inl v)) :
    ∃ (t : Place → G) (a : rootsOfUnity n K) (k : E),
      k ∈ D.liftedLevelAway (Sum.inl '' (X : Set Z)) ∧
      e = kpAdelicComplexLift D j t * inl D.cocycle a * k := by
  let H := adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r + 1)
  have heH (v : Z) : D.placeCoordinate (.inl v) e ∈ H (.inl v) := by
    by_cases hv : v ∈ X
    · rw [he v hv]
      exact Subgroup.one_mem _
    exact he' v hv
  let y : ∀ i, H i := Sum.rec (fun v => ⟨D.placeCoordinate (.inl v) e, heH v⟩) (fun _ => 1)
  let x (i : KTheory.NumberFieldPlace K) := D.levelLift i (y i)
  have hx (i) : x i ∈ D.liftedLevel i := ⟨y i, rfl⟩
  let k := D.coverMap ⟨x, Eventually.of_forall hx⟩
  have hk : k ∈ D.liftedLevelAway (Sum.inl '' (X : Set Z)) := by
    refine D.mem_liftedLevelAway_iff.mpr ⟨⟨x, Eventually.of_forall hx⟩, hx, ?_, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    have h1 : y (.inl v) = 1 := Subtype.ext (he v hv)
    change D.levelLift _ (y (.inl v)) = 1
    rw [h1, map_one]
  let z := e * k⁻¹
  have hz (v : Z) : D.placeCoordinate (.inl v) z = 1 := by
    have hk' : D.placeCoordinate (.inl v) k = D.placeCoordinate (.inl v) e := rfl
    rw [show z = e * k⁻¹ from rfl, map_mul, map_inv, hk', mul_inv_cancel]
  refine ⟨kpSplitComplexCoordinates D z, (kpSplitFinitePart j z).left, k, hk, ?_⟩
  rw [← kpNumberFieldAdelicProjection_ker_commute D _ (kpNumberFieldAdelicProjection_inl D _) _,
    ← kpSplitFinitePart_of_archimedean (j := j) hj hz, kpSplitFinitePart_mul_lift]
  exact (inv_mul_cancel_right e k).symm

variable (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1) (σ : RationalGL K (r + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (r + 1) γ)
  (ω : kpPowerCenterPreimage D c →* ℂˣ) {ε : rootsOfUnity n K →* ℂˣ}
  [CompactSpace (AdeleQuotient K)]

local notation "S" => kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω
local notation "N" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ

omit [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)] in
private theorem reference_families (b : Place → ℂˣ) (k : Place → Fin (r + 1) → ℤ)
    (s : Place → P) :
    ∃ (B : Place → P → G → ℂ) (C : Place → P → ℂ),
      (∀ v, IsKPComplexKFiniteFlatFamily (k v) (B v)) ∧ (∀ v, Differentiable ℂ (C v)) ∧
      (∀ v, ∀ z ∈ kpComplexDominantRegion (r + 1), C v z = kpScaledIntegral (b v) 1 (B v z)) ∧
      (∏ v, C v (s v)) ≠ 0 := by
  choose B C hB hd he hn _ using fun v : Place =>
    exists_kpComplexKFiniteFlatFamily_openCellIntegral_ne_zero complexStandardMeasure (b v) (k v) (s v)
  exact ⟨B, C, hB, hd, fun v z hz => (he v z hz).trans (kpScaledIntegral_eq _ _ _).symm,
    Finset.prod_ne_zero_iff.mpr fun v _ => hn v⟩

set_option maxHeartbeats 2000000 in
private theorem replace_split_argument
    (hω : IsKPEisensteinCharacter D c σ ε ω) {j : KPComplexPlaceLiftFamily D}
    (hj : IsKPComplexPlaceSplitting D j) {k : Place → Fin (r + 1) → ℤ} {s : Place → P}
    (hexp : KPComplexSphericalExpansion D S j k s)
    (θ : (E → ℂ) → E → ℂ) (ψ : AddChar (Adeles K) Circle) (b : Place → ℂˣ)
    (hcmp : HasKPTranslatedResidueComparison D c hOpen hπ hA σ hσ ω θ ψ b j)
    (T : (E → ℂ) → E → ℂ)
    (hT : letI := D.adelicTopology
          ∀ f, T f = borelWhittakerCoefficient N ψ (θ f))
    (ha : ∀ f ∈ S, ∀ g ∈ S, T (f + g) = T f + T g)
    (hs : ∀ a : ℂ, ∀ f ∈ S, T (a • f) = a • T f) :
    ∃ a : E → ℂ, ∀ X : Set (KTheory.NumberFieldPlace K),
      ∀ f ∈ S, (∀ l ∈ D.liftedLevelAway X, ∀ x, f (x * l) = f x) →
      ∀ t : Place → G, ∃ g ∈ S, HasKPInfiniteFactor D a g ∧
        (∀ l ∈ D.liftedLevelAway X, ∀ x, g (x * l) = g x) ∧
        ∀ h : kpFiniteAdelicCover D, T f (h.val * kpAdelicComplexLift D j t) = T g h := by
  obtain ⟨B, C, hB, hd, he, hn⟩ := reference_families b k s
  obtain ⟨a, hcommon⟩ := exists_kpComplexCommonFactor (j := j) (fun v => (hj v).2) ε
    (fun v => B v (s v))
  refine ⟨a, ?_⟩
  intro X f hf hfix t
  let L := D.liftedLevelAway X
  let good (g : E → ℂ) := g ∈ S ∧ HasKPInfiniteFactor D a g ∧ ∀ l ∈ L, ∀ x, g (x * l) = g x
  have sm (d : ℂ) {g : E → ℂ} (hg : good g) : good (d • g) := by
    obtain ⟨hg, ⟨β, hβ⟩, hfixg⟩ := hg
    refine ⟨(S).smul_mem d hg, ⟨d • β, fun h z hz => ?_⟩, fun l hl x => ?_⟩
    · simp only [Pi.smul_apply, hβ h z hz, smul_eq_mul, mul_assoc]
    · simp only [Pi.smul_apply, hfixg l hl]
  suffices f ∈ S ∧ ∃ g, good g ∧ ∀ h : kpFiniteAdelicCover D,
      T f (h.val * kpAdelicComplexLift D j t) = T g h by
    obtain ⟨-, g, ⟨hg, hg', hg''⟩, heq⟩ := this
    exact ⟨g, hg, hg', hg'', heq⟩
  have hspan := hexp X f ⟨hf, hfix⟩
  clear hf hfix
  induction hspan using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨hf, -⟩, β, F, hF, hfac, hrep⟩ := hf
    obtain ⟨g, ⟨hg, hfixg⟩, hfacg⟩ := hrep B hB
    have hg' : good g := ⟨hg, ⟨β, hcommon g β
      (kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hω hg.1) hfacg⟩, hfixg⟩
    choose A hA' he' using fun v => exists_kpScaledIntegral_continuation (b v) (t v) (hF v)
    let d := (∏ v, A v (s v)) / ∏ v, C v (s v)
    refine ⟨hf, d • g, sm d hg', fun h => ?_⟩
    have hh := hcmp f g hf hg β k F B (fun v => (hF v).1) (fun v => (hB v).1) s
      hfac hfacg t 1 A C hA' hd he' he h
    rw [map_one, mul_one] at hh
    rw [hs d g hg, Pi.smul_apply, smul_eq_mul, hT, hT, mul_comm d,
      ← mul_div_assoc]
    exact (eq_div_iff hn).mpr hh
  | zero =>
    have hz := hs 0 0 (Submodule.zero_mem _)
    rw [zero_smul, zero_smul] at hz
    exact ⟨Submodule.zero_mem _, 0, ⟨Submodule.zero_mem _, ⟨0, by simp⟩, by simp⟩, by simp [hz]⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨hf, f', ⟨hf', ⟨β, hβ⟩, hfixf⟩, ef⟩ := ihf
    obtain ⟨hg, g', ⟨hg', ⟨δ, hδ⟩, hfixg⟩, eg⟩ := ihg
    refine ⟨add_mem hf hg, f' + g', ⟨add_mem hf' hg', ⟨β + δ, fun h z hz => ?_⟩,
      fun l hl x => ?_⟩, fun h => ?_⟩
    · simp only [Pi.add_apply, hβ h z hz, hδ h z hz, add_mul]
    · simp only [Pi.add_apply, hfixf l hl, hfixg l hl]
    · rw [ha f hf g hg, ha f' hf' g' hg', Pi.add_apply, Pi.add_apply, ef, eg]
  | smul d f _ ih =>
    obtain ⟨hf, g, hg, eg⟩ := ih
    refine ⟨(S).smul_mem d hf, d • g, sm d hg, fun h => ?_⟩
    rw [hs d f hf, hs d g hg.1, Pi.smul_apply, Pi.smul_apply, eg]

set_option maxHeartbeats 2400000 in
private theorem replace_infinite_factor {l : Fin (r + 1) → ℝ}
    (huni : HasKPExceptionalUniformBounds D c hOpen hπ hA σ hσ ε)
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hexc : IsKPAdelicExceptionalCharacter D c ω)
    (χ : Fin (r + 1) → Fin (r + 1) → HeckeCharacter K)
    (hχ : ∀ i j : Fin (r + 1), i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin (r + 1) → Fin (r + 1) → ℂ → ℂ)
    (hΛ : ∀ i j : Fin (r + 1), i < j → (χ i j).IsCompletedLFunction (Λ i j))
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    {k : Place → Fin (r + 1) → ℤ} {s : Place → P}
    (hexp : KPComplexSphericalExpansion D S j k s)
    {Eis : (Fin (r + 1) → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
    {U : Set (Fin (r + 1) → ℂ)}
    (hEis : ∀ ν : Fin (r + 1) → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      ∀ f ∈ S,
      ∀ F : (Fin (r + 1) → ℂ) → D.cocycle.Extension → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
        Eis ν f = kpEisensteinSeries D σ (F ν))
    (hmer : ∀ f ∈ S, ∀ x : E, IsMeromorphicOn 𝓘(ℂ, Fin (r + 1) → ℂ) (fun ν => Eis ν f x) U)
    {θ : (E → ℂ) → E → ℂ} (hθ : IsKPExceptionalResidue D S Λ Eis U θ)
    (X : Finset Z) (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) :
    let L := D.liftedLevelAway (Sum.inl '' (X : Set Z))
    let W := (letI := D.adelicTopology
              borelWhittakerCoefficient N ψ)
    ∃ a : E → ℂ, ∀ φ ∈ Submodule.span ℂ (θ '' (S : Set _)),
      (∀ k ∈ L, ∀ x, φ (x * k) = φ x) →
      ∀ e : E, (∀ v ∈ X, D.placeCoordinate (.inl v) e = 1) →
        (∀ v : Z, v ∉ X → D.placeCoordinate (.inl v) e ∈
          adelicTameLinearLevel kpNumberFieldIntegralRings (kpNumberFieldTamePlaces (K := K) n)
            (r + 1) (.inl v)) →
        ∃ f ∈ S, HasKPInfiniteFactor D a f ∧ (∀ k ∈ L, ∀ x, f (x * k) = f x) ∧
          ∀ h ∈ kpFiniteAdelicCover D, W φ (h * e) = W (θ f) h := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  intro L W
  have hψne : ψ ≠ 1 := by
    obtain ⟨x, hx⟩ := hψ1
    exact fun h => hx (by rw [h]; rfl)
  obtain ⟨b, hb⟩ := exists_kpComplexWhittakerScale ψ hψ hψK hψne
  obtain ⟨hinv, hcmp⟩ := kpTranslatedResidueComparison D c hOpen hπ hA σ hσ ω huni hω hl hexc
    χ hχ Λ hΛ (j := j) (fun v => (hj v).2) hEis hmer hθ ψ hψ hψK hψ1 hb
  have hΛm : ∀ i j : Fin (r + 1), i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  obtain ⟨hadd, hsm⟩ := hθ.map_add_smul_kFinite D c hOpen hπ hA σ hσ ω hω hl hEis hmer hΛm
  obtain ⟨u, hu, huN, hur⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  let T (f : E → ℂ) := W (θ f)
  have ha : ∀ f ∈ S, ∀ g ∈ S, T (f + g) = T f + T g := by
    intro f hf g hg
    unfold T
    rw [hadd f hf g hg]
    exact borelWhittakerCoefficient_add N u hu huN hur ψ hψ hψK (hinv f hf) (hinv g hg)
  have hsmul : ∀ d : ℂ, ∀ f ∈ S, T (d • f) = d • T f := by
    intro d f hf
    unfold T
    rw [hsm d f hf]
    exact borelWhittakerCoefficient_smul N u hu huN hur ψ hψ hψK (hinv f hf) d
  obtain ⟨a, hrep⟩ := replace_split_argument D c hOpen hπ hA σ hσ ω hω hj hexp θ ψ b hcmp T
    (fun _ => rfl) ha hsmul
  refine ⟨a, ?_⟩
  intro φ hφ hfix e he he'
  let Y : Set (KTheory.NumberFieldPlace K) := Sum.inl '' (X : Set Z)
  obtain ⟨f, hf, rfl, hfL⟩ := hθ.exists_spherical_lift_kFinite D c hOpen hπ hA σ hσ ω hω hl
    hEis hmer hΛm Y φ hφ hfix
  obtain ⟨t, z, l', hl', rfl⟩ := split_level_argument D (j := j) (fun v => (hj v).2) X e he he'
  let d := (ε z : ℂ)
  have hdf : d • f ∈ S := (S).smul_mem _ hf
  have hdfL : ∀ y ∈ L, ∀ x, (d • f) (x * y) = (d • f) x := by
    intro y hy x
    simp only [Pi.smul_apply, hfL y hy]
  obtain ⟨g, hg, hga, hgL, hgW⟩ := hrep Y (d • f) hdf hdfL t
  refine ⟨g, hg, hga, hgL, ?_⟩
  intro h hh
  let z' := inl D.cocycle z
  have hz : p z' = 1 := kpNumberFieldAdelicProjection_inl D z
  have hR : Whittaker.rightTranslation ℂ E z' f = d • f := by
    funext x
    change f (x * z') = d * f x
    rw [← kpNumberFieldAdelicProjection_ker_commute D _ hz x]
    exact kpEisensteinSection_isGenuine D σ c hOpen hπ hA hσ hω hf.1 z x
  have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm (hmer 0 (Submodule.zero_mem _) 1).2.1
  have hz' : AdelicGL.infinite K (r + 1) (p z') = 1 := by rw [hz, map_one]
  have heq : θ (d • f) = fun x => θ f (x * z') := by
    rw [← hR]
    exact kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one D c hOpen hπ hA σ hσ ω
      hω hl hEis hmer hne hθ hf hz'
  have hlW (x : E) : W (θ f) (x * l') = W (θ f) x := by
    unfold W
    rw [← borelWhittakerCoefficient_mul_right, funext (hfix l' hl')]
  rw [← mul_assoc h _ l', hlW, ← mul_assoc]
  refine Eq.trans ?_ (hgW ⟨h, hh⟩)
  change W (θ f) (h * kpAdelicComplexLift D j t * z') = W (θ (d • f)) (h * kpAdelicComplexLift D j t)
  rw [heq]
  exact (borelWhittakerCoefficient_mul_right N ψ (θ f) z' _).symm

end Replacement

set_option maxHeartbeats 2200000 in
/-- A single archimedean factor realizes the translated finite restrictions of all
spherical exceptional Whittaker coefficients over a totally imaginary field. -/
theorem kpThetaWhittakerInfiniteFactor : KPThetaWhittakerInfiniteFactorStatement.{u} := by
  intro K _ _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  obtain ⟨j, hj⟩ := exists_kpComplexPlaceLiftFamily hζ c hc ρ hJ s hs hπ hcoeff
  have huni := kpExceptionalUniformBounds K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hEis hmer θ hθ _ X _
  obtain ⟨k, z, hlocal⟩ := exists_kpComplexInducingParameters D c hOpen hπ hA σ hσ ω hω hj
  have hexp := kpComplexSphericalExpansion_of_principalSeries D c hOpen hπ hA σ hσ ω
    (k := k) (s := z) (Nat.succ_pos r) hω hj hlocal
  exact replace_infinite_factor D c hOpen hπ hA σ hσ ω huni hω hl hexc χ hχ Λ hΛ hj hexp
    hEis hmer hθ X

end Langlands.KazhdanPatterson
