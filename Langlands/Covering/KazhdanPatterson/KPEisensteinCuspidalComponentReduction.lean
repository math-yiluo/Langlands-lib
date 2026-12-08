import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Covering.GenuineBorelHolomorphicAverage
import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Covering.GenuineEisensteinSeries
import Langlands.Global.AdelicRepresentationHeight

/-!
# Detection by the Borel constant term for Kazhdan–Patterson Eisenstein jets, from two inputs

This module defines, on the adelic cover of a Kazhdan–Patterson cocycle datum, cuspidal test
functions along a standard block parabolic subgroup `P` and the vanishing of the cuspidal
component of a function along `P`, measured against the pseudo-Eisenstein series of such test
functions. It states two inputs and proves that together they imply
`KPEisensteinConstantTermDetectionStatement`.

* `KPBorelCuspidalSupportDetectionStatement`: a smooth metaplectic form whose Borel constant term
  vanishes and whose cuspidal components along all non-Borel standard parabolic subgroups vanish
  is zero (Mœglin–Waldspurger, I.3.4).
* `KPEisensteinJetCuspidalComponentStatement`: the derivatives along complex lines of a
  holomorphic regularization of the continued Kazhdan–Patterson Eisenstein series have vanishing
  cuspidal components along all non-Borel standard parabolic subgroups (Mœglin–Waldspurger,
  II.1.7 and IV.1.9).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.Covering.GenuineAutomorphic _root_.MeasureTheory
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Manifold _root_.Topology ENNReal

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

universe u w

section Definitions

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- Cuspidal test functions along the standard block parabolic subgroup `P = M N` of shape `P`.
A function `χ` on the adelic cover is one when it is continuous; left invariant under the lifts
`σ γ` of the rational points `γ ∈ P(K)`; left invariant under the canonical lifts
`U.lift h X` of those adelic block unipotent elements whose image in `GL_r(𝔸_K)` lies in the
unipotent radical `N(𝔸_K)`; and cuspidal along `M`: for every block shape `(a, b)` with `0 < a`,
`0 < b` whose unipotent radical is not contained in `N`, the average `blockUnipotentAverage` of
`χ` along the lifted radical of shape `(a, b)` is zero. Here `U` is
`kpNumberFieldUnipotentLiftFamily`. -/
def IsKPCuspidalTest (P : BlockShape r) (χ : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  Continuous χ ∧
    (∀ γ ∈ P.parabolic K, ∀ g, χ (σ γ * g) = χ g) ∧
    (∀ {a b : ℕ} (h : a + b = r) (X : AdelicBlockUnipotent K a b),
      kpNumberFieldAdelicProjection D
          ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h X) ∈
        P.unipotentSubgroup (AdeleRing (𝓞 K) K) →
      ∀ g, χ ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h X * g) = χ g) ∧
    ∀ {a b : ℕ} (h : a + b = r), 0 < a → 0 < b →
      (¬ ∀ X : AdelicBlockUnipotent K a b, kpNumberFieldAdelicProjection D
          ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h X) ∈
        P.unipotentSubgroup (AdeleRing (𝓞 K) K)) →
      blockUnipotentAverage ((kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ).lift h) χ = 0

/-- Vanishing of the cuspidal component of `φ` along the standard block parabolic subgroup of
shape `P`, tested against pseudo-Eisenstein series. For every left Haar measure `μ` on the adelic
cover (with its Borel σ-algebra), every fundamental domain `F` of the left action of the lifted
rational points `σ (GL_r(K))`, and every cuspidal test function `χ` along `P` whose majorant
`∑_{γ ∈ P(K) \ GL_r(K)} |χ (σ γ g)|` is rapidly decreasing on `F` (every power of the adelic
matrix height times it has finite integral over `F`), the product of `φ` with the pseudo-Eisenstein
series `genuineEisensteinSeries σ P χ` is integrable on `F` and has integral zero over `F`. -/
def KPHasVanishingCuspidalComponent (P : BlockShape r) (φ : D.cocycle.Extension → ℂ) : Prop :=
  letI := D.adelicTopology
  letI : MeasurableSpace D.cocycle.Extension := borel _
  ∀ (μ : Measure D.cocycle.Extension), μ.IsHaarMeasure →
    ∀ F : Set D.cocycle.Extension, IsFundamentalDomain σ.range F μ →
    ∀ χ : D.cocycle.Extension → ℂ, IsKPCuspidalTest D hOpen hπ hA σ hσ P χ →
      (∀ N : ℕ, ∫⁻ g in F, ENNReal.ofReal
          (AdelicMatrixHeight.height K r (kpNumberFieldAdelicProjection D g) ^ N) *
          ∑' c : RationalParabolicCosets K P, ‖χ (σ (Quotient.out c) * g)‖ₑ ∂μ < ∞) →
      IntegrableOn (fun g => φ g * genuineEisensteinSeries σ P χ g) F μ ∧
        ∫ g in F, φ g * genuineEisensteinSeries σ P χ g ∂μ = 0

end Definitions

/-- Detection of smooth metaplectic forms by their Borel constant term and their cuspidal
components (Mœglin–Waldspurger, I.3.4). For a Kazhdan–Patterson cocycle datum, a smooth
metaplectic form `φ` whose Borel constant term vanishes and whose cuspidal components along all
standard block parabolic subgroups other than the Borel subgroup vanish
(`KPHasVanishingCuspidalComponent`) is zero. -/
def KPBorelCuspidalSupportDetectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (φ : D.cocycle.Extension → ℂ),
    letI := D.adelicTopology
    IsKPSmoothMetaplecticForm D σ ε φ →
    borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) φ = 0 →
    (∀ P : BlockShape r, P ≠ BlockShape.singletons r →
      KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ) →
    φ = 0

/-- Vanishing of the non-Borel cuspidal components of the Eisenstein jets. With the data and the
hypotheses of `KPEisensteinConstantTermDetectionStatement` (the continued series `Eis ν f` on `U`,
an open set `W`, a scalar `d` and a family `G` holomorphic on `W` with `d ν * Eis ν f = G ν` on
`W ∩ U` and smooth metaplectic derivatives `lineJet G ν e j`), for every `ν ∈ W`, every direction
`e` and every `j`, the cuspidal component of `lineJet G ν e j` along every standard block
parabolic subgroup other than the Borel subgroup vanishes. -/
def KPEisensteinJetCuspidalComponentStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ (W : Set (Fin r → ℂ)) (d : (Fin r → ℂ) → ℂ)
        (G : (Fin r → ℂ) → D.cocycle.Extension → ℂ),
        IsOpen W → DifferentiableOn ℂ d W →
        (∀ g : D.cocycle.Extension, DifferentiableOn ℂ (fun ν => G ν g) W) →
        (∀ g : D.cocycle.Extension, ∀ ν ∈ W ∩ U, d ν * Eis ν f g = G ν g) →
        (∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ),
          IsKPSmoothMetaplecticForm D σ ε (lineJet G ν e j)) →
        ∀ ν ∈ W, ∀ (e : Fin r → ℂ) (j : ℕ) (P : BlockShape r), P ≠ BlockShape.singletons r →
          KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P (lineJet G ν e j)

/-- The two inputs imply detection by the Borel constant term for the Eisenstein jets. -/
theorem kpEisensteinConstantTermDetection_of_inputs
    (hSupp : KPBorelCuspidalSupportDetectionStatement.{u, w})
    (hJet : KPEisensteinJetCuspidalComponentStatement.{u, w}) :
    KPEisensteinConstantTermDetectionStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D c _ _ hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf W d G
    hWo hd hGd hGE hGsm ν hν e N b hct g
  letI := D.adelicTopology
  let LU := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa only [borelConstantTerm_smallRank] using hct g
  -- The combination `φ` of the derivatives is a smooth metaplectic form.
  let φ : D.cocycle.Extension → ℂ := fun x => ∑ i ∈ Finset.range N, b i * lineJet G ν e i x
  have hφ : IsKPSmoothMetaplecticForm D σ ε φ :=
    isKPSmoothMetaplecticForm_sum hr hOpen hπ N b fun i => hGsm ν hν e i
  -- Its Borel constant term vanishes: on continuous functions invariant under the rational upper
  -- unitriangular matrices the constant term is the continuous linear form `borelDomainAverage`.
  have hφct : borelConstantTerm LU φ = 0 := by
    letI := D.adelic_isTopologicalGroup hOpen
    let p := kpNumberFieldAdelicProjection D
    have hp : IsLocalHomeomorph p := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
    have hn : 0 < n := Nat.pos_of_neZero n
    have hcent : p.ker ≤ Subgroup.center D.cocycle.Extension := by
      intro z hz
      exact Subgroup.mem_center_iff.mpr fun x =>
        (kpNumberFieldAdelicProjection_ker_commute D z hz x).symm
    have hpow : ∀ z ∈ p.ker, z ^ n = 1 := kpNumberFieldAdelicProjection_ker_pow D hA
    have hsurj := kpNumberFieldAdelicProjection_surjective D
    let L := borelUnipotentSplitting hcent hpow hn hsurj
    have hLc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj hp
    have hL : IsCompatibleBorelLift LU L.val :=
      isCompatibleBorelLift_splitting LU hn hcent hpow hsurj
    have hLrat (a : upperUnipotent r K) : L.val (rationalUpperUnipotent a) = σ a.val :=
      borelUnipotentSplitting_rational hn hcent hpow LU hsurj a
    obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
    let J (i : ℕ) : C(D.cocycle.Extension, ℂ) := ⟨lineJet G ν e i, (hGsm ν hν e i).1⟩
    have hJ (i : ℕ) (a : upperUnipotent r K) (x : D.cocycle.Extension) :
        J i (L.val (rationalUpperUnipotent a) * x) = J i x := by
      change lineJet G ν e i _ = lineJet G ν e i x
      rw [hLrat]
      exact (hGsm ν hν e i).2.2.1 a.val x
    let Φ : C(D.cocycle.Extension, ℂ) := ∑ i ∈ Finset.range N, b i • J i
    have hΦ (x : D.cocycle.Extension) : Φ x = ∑ i ∈ Finset.range N, b i * J i x := by
      simp only [Φ, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    have hΦφ : ⇑Φ = φ := funext hΦ
    have hΦrat (a : upperUnipotent r K) (x : D.cocycle.Extension) :
        Φ (L.val (rationalUpperUnipotent a) * x) = Φ x := by
      simp only [hΦ, hJ]
    funext x
    rw [← hΦφ, borelConstantTerm_eq_borelDomainAverage LU μ hμ L.val hLc hL hLrat Φ hΦrat x,
      Pi.zero_apply, ← hct x]
    simp only [Φ, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← borelConstantTerm_eq_borelDomainAverage LU μ hμ L.val hLc hL hLrat (J i) (hJ i) x]
    rfl
  -- Its cuspidal components along the non-Borel standard parabolic subgroups vanish.
  have hcusp : ∀ P : BlockShape r, P ≠ BlockShape.singletons r →
      KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ := by
    intro P hP μ hμ F hF χ hχ hdec
    have hi (i : ℕ) := hJet K n r A D c hOpen hπ hA σ hσ ε ω l hchar hexp Eis U hdom hmer f hf W
      d G hWo hd hGd hGE hGsm ν hν e i P hP μ hμ F hF χ hχ hdec
    have heq : (fun g => φ g * genuineEisensteinSeries σ P χ g) = fun g =>
        ∑ i ∈ Finset.range N, b i * (lineJet G ν e i g * genuineEisensteinSeries σ P χ g) := by
      funext g
      simp only [φ, Finset.sum_mul, mul_assoc]
    rw [heq]
    have hint (i : ℕ) := Integrable.const_mul (hi i).1 (b i)
    refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
    rw [integral_finsetSum _ fun i _ => hint i]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hi i).2, mul_zero]
  exact congrFun (hSupp K n r A D hOpen hπ hA σ hσ ε φ hφ hφct hcusp) g

end Langlands.KazhdanPatterson
