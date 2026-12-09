import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningScalarCocycle
import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel

/-! # Covariance of normalized Kazhdan–Patterson intertwining values -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ε : A →* ℂˣ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "Weyl" => Equiv.Perm (Fin r)

private abbrev normalizedStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ k m : Fin r, k < m → (n : ℝ) * ((l m + (ν m).re) - (l k + (ν k).re)) < 1}

variable {ω ω₁ : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}
  {f : D.cocycle.Extension → ℂ} {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}

private theorem eqOn_strip_of_eq_on_dominant_regular
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
    {H H' : V → ℂ}
    (hH : DifferentiableOn ℂ H (normalizedStrip n l)) (hH' : DifferentiableOn ℂ H' (normalizedStrip n l))
    (heq : ∀ ν, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
      IsKPIntertwiningNormalizationRegular n Λ ν → H ν = H' ν) :
    Set.EqOn H H' (normalizedStrip n l) := by
  obtain ⟨x, hx, hxdom⟩ :=
    (dense_kpIntertwiningNormalizationRegular n hΛ).inter_nhds_nonempty
      (eventually_dominant (dominant_basePoint l))
  have hxreg := (isOpen_kpIntertwiningNormalizationRegular n Λ).mem_nhds hx
  have han := Langlands.Analysis.SeveralComplex.analyticOnNhd_of_differentiableOn
    (isOpen_strip n l) (hH.sub hH')
  have hz : Set.EqOn (fun ν => H ν - H' ν) 0 (normalizedStrip n l) :=
    han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_strip n l).isPreconnected
      (mem_strip_of_dominant n hxdom) (by
        filter_upwards [eventually_dominant hxdom, hxreg] with ν hdom hreg
        exact sub_eq_zero.mpr (heq ν hdom hreg))
  exact fun ν hν => sub_eq_zero.mp (hz hν)

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))
  (w : Equiv.Perm (Fin r)) (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
  (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)

include hN hω hl hχ hχinv hΛ hf hF in
/-- Evaluation of a normalized flat value is holomorphic on the strip for the exponent. -/
theorem IsKPNormalizedIntertwiningFamily.differentiableOn_flatValue (g : E) :
    DifferentiableOn ℂ (fun ν => N w (F ν) g) (normalizedStrip n l) := by
  have hdual i j (hij : i < j) : (χ i j)⁻¹.IsCompletedLFunction (Λ j i) := by
    rw [← hχinv i j hij.ne]
    exact hΛ j i hij.ne.symm
  exact (hN ω l hω hl χ (fun i j hij => hχ i j hij.ne) Λ (fun i j => Λ j i)
    (fun i j hij => hΛ i j hij.ne) hdual w f hf F hF g).1

include hN hω hl hχ hχinv hΛ hf hF in
/-- On the dominant chamber at ordered-root regular values, the normalized operator is
the intertwining integral multiplied by its completed root factor. -/
theorem IsKPNormalizedIntertwiningFamily.eq_factor_mul_integral {ν : V}
    (hdom : IsKPEisensteinDominant (fun i => l i + (ν i).re))
    (hreg : IsKPIntertwiningNormalizationRegular n Λ ν) (g : E) :
    letI := D.adelicTopology
    N w (F ν) g = kpIntertwiningNormalizationFactor n Λ w ν *
      borelIntertwiningIntegral U μ w (F ν) g := by
  let := D.adelicTopology
  have hdual i j (hij : i < j) : (χ i j)⁻¹.IsCompletedLFunction (Λ j i) := by
    rw [← hχinv i j hij.ne]
    exact hΛ j i hij.ne.symm
  have harg (i j : Fin r) :
      1 - n * (ν i - ν j) = 1 + n * (ν j - ν i) := by ring
  have hpos (p : Fin r × Fin r) (hp : p ∈ permutationInversions r w) : p.1 < p.2 :=
    ((mem_permutationInversions_iff r w p).mp hp).1
  have han p (hp : p ∈ permutationInversions r w) :
      AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) ∧
      AnalyticAt ℂ (Λ p.2 p.1) (1 - n * (ν p.1 - ν p.2)) := by
    rw [harg]
    exact ⟨(hreg _ _ (hpos p hp).ne).1, (hreg _ _ (hpos p hp).ne.symm).1⟩
  have hne :
      (∏ p ∈ permutationInversions r w, Λ p.2 p.1 (1 - n * (ν p.1 - ν p.2))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by
      rw [harg]
      exact (hreg _ _ (hpos p hp).ne.symm).2
  have hI := (hN ω l hω hl χ (fun i j hij => hχ i j hij.ne) Λ (fun i j => Λ j i)
    (fun i j hij => hΛ i j hij.ne) hdual w f hf F hF g).2 ν hdom han
  rw [kpIntertwiningNormalizationFactor_eq_div, div_mul_eq_mul_div]
  exact (eq_div_iff hne).2 (by simpa only [permutationInversions, mul_comm] using hI.symm)

include hN hω hl hχ hχinv hΛ hf hF in
/-- The normalized flat values throughout the strip share a single finite level. -/
theorem IsKPNormalizedIntertwiningFamily.eventually_right_invariant_flatValue :
    letI := D.adelicTopology
    ∀ᶠ k in 𝓝 (1 : E), AdelicGL.infinite K r (P k) = 1 →
      ∀ ν ∈ normalizedStrip n l, ∀ g : E, N w (F ν) (g * k) = N w (F ν) g := by
  let := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hlevel : HasFiniteLevel P f := hf.1.2.2.1
  filter_upwards [hlevel, eventually_mem_standardCompact hp] with k hk hcompact
  intro hinf ν hν g
  refine eqOn_strip_of_eq_on_dominant_regular hΛ
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf hF (g * k))
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf hF g) ?_ hν
  intro y hyd hyr
  rw [hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf hF hyd hyr (g * k),
    hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf hF hyd hyr g,
    ← borelIntertwiningIntegral_comp_right]
  have hflat : (fun x => F y (x * k)) = F y := by
    rw [hF.eq_flatBorelFamily, ← flatBorelFamily_comp_right_of_mem_standardCompact P y f (hcompact hinf)]
    rw [show (fun x : E => f (x * k)) = f from funext (hk hinf)]
  rw [hflat]

include hN hω hl hχ hχinv hΛ hf hF in
/-- Untwisting a normalized flat value on the strip preserves finite level. -/
theorem IsKPNormalizedIntertwiningFamily.hasFiniteLevel_untwist {ν : V} (hν : ν ∈ normalizedStrip n l) :
    letI := D.adelicTopology
    HasFiniteLevel P (flatBorelFamily P (N w (F ν)) (-fun i => ν (w⁻¹ i))) := by
  let := D.adelicTopology
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hlevel : HasFiniteLevel P (N w (F ν)) :=
    (hN.eventually_right_invariant_flatValue hω hl hχ hχinv hΛ w hf hF).mono
      (fun _ hk hinf => hk hinf ν hν)
  exact hlevel.flatBorelFamily hp _

include hN hω hl hχ hχinv hΛ hf hF in
/-- Each fixed evaluation of the height-untwisted normalized value is holomorphic on the strip. -/
theorem IsKPNormalizedIntertwiningFamily.differentiableOn_untwist (g : E) :
    DifferentiableOn ℂ
      (fun ν : V => flatBorelFamily P (N w (F ν)) (-fun i => ν (w⁻¹ i)) g)
      (normalizedStrip n l) := by
  unfold flatBorelFamily
  have hw : Differentiable ℂ (fun ν : V => -fun i => ν (w⁻¹ i)) := by fun_prop
  exact ((differentiable_borelHeightCharacter _).comp hw).differentiableOn.mul
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf hF g)

include hN hω hl hχ hχinv hΛ hf hF in
/-- The untwisted normalized value satisfies the Borel-induction law of the Weyl-conjugate
character and is left invariant under the rational torus. -/
theorem IsKPNormalizedIntertwiningFamily.covariance_untwist
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁)
    {ν : V} (hν : ν ∈ normalizedStrip n l) :
    letI := D.adelicTopology
    let G := flatBorelFamily P (N w (F ν)) (-fun i => ν (w⁻¹ i))
    IsBorelInducedLaw P U (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c)
      ω₁ G ∧ G ∈ rationalTorusInvariantFunctions σ := by
  let := D.adelicTopology
  let G (y : V) := flatBorelFamily P (N w (F y)) (-fun i => y (w⁻¹ i))
  let I (y : V) := kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (F y) y
  have hhol (g : E) : DifferentiableOn ℂ (fun y => G y g) (normalizedStrip n l) :=
    hN.differentiableOn_untwist hω hl hχ hχinv hΛ w hf hF g
  have hfactor (y : V) (hyd : IsKPEisensteinDominant (fun i => l i + (y i).re))
      (hyr : IsKPIntertwiningNormalizationRegular n Λ y) (g : E) :
      G y g = kpIntertwiningNormalizationFactor n Λ w y * I y g := by
    unfold G I kpNormalizedIntertwining flatBorelFamily
    rw [hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf hF hyd hyr g, mul_left_comm]
  have hI (y : V) :
      IsBorelInducedLaw P U (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c)
        ω₁ (I y) ∧ I y ∈ rationalTorusInvariantFunctions σ :=
    isBorelInducedLaw_kpNormalizedIntertwining D c hOpen hπ hA σ hσ μ hμ w hω₁ hf hF y
  change IsBorelInducedLaw P U _ _ ω₁ (G ν) ∧ G ν ∈ rationalTorusInvariantFunctions σ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro m g
    let b : ℂ := (ω₁ m : ℂ) *
      (borelHalfModulus P ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩ : ℂ)
    change G ν (m * g) = b * G ν g
    refine eqOn_strip_of_eq_on_dominant_regular hΛ (hhol _) ((hhol _).const_mul b) ?_ hν
    intro y hyd hyr
    rw [hfactor y hyd hyr (m * g), hfactor y hyd hyr g, (hI y).1.1 m g]
    exact mul_left_comm _ _ _
  · intro a b hab x g
    exact eqOn_strip_of_eq_on_dominant_regular hΛ (hhol _) (hhol _) (fun y hyd hyr => by
      rw [hfactor y hyd hyr ((U).lift hab x * g), hfactor y hyd hyr g, (hI y).1.2 hab x g]) hν
  · intro t g
    exact eqOn_strip_of_eq_on_dominant_regular hΛ (hhol _) (hhol _) (fun y hyd hyr => by
      rw [hfactor y hyd hyr (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) * g),
        hfactor y hyd hyr g, (hI y).2 t g]) hν

/-- On the normalization strip, the untwisted values have finite level and satisfy the
induction law and rational-torus invariance for the conjugate character. -/
def KPNormalizedFlatValueCovariance (N : Weyl → (E → ℂ) → E → ℂ) (F : V → E → ℂ)
    (l : Fin r → ℝ) (w : Weyl) (ω₁ : kpPowerCenterPreimage D c →* ℂˣ) : Prop :=
  letI := D.adelicTopology
  ∀ ν ∈ normalizedStrip n l,
    let G := flatBorelFamily P (N w (F ν)) (-fun i => ν (w⁻¹ i))
    HasFiniteLevel P G ∧
      IsBorelInducedLaw P U (kpPowerCenterPreimage D c) (kpPowerCenterPreimage_le_borelPreimage D c)
        ω₁ G ∧ G ∈ rationalTorusInvariantFunctions σ

include hN hω hl hχ hχinv hΛ hf hF in
theorem IsKPNormalizedIntertwiningFamily.flatValueCovariance
    (hμ : IsCovolumeOneAdeleHaar μ)
    (hω₁ : IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁) :
    KPNormalizedFlatValueCovariance (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
      N F l w ω₁ :=
  fun _ hν => ⟨hN.hasFiniteLevel_untwist hω hl hχ hχinv hΛ w hf hF hν,
    hN.covariance_untwist hω hl hχ hχinv hΛ w hf hF hμ hω₁ hν⟩

/-- For a function with the covariance and finite level of the untwisted normalized value,
archimedean smoothness is equivalent to membership in the induced section space. -/
theorem KPNormalizedFlatValueCovariance.mem_sections_iff
    (hG : KPNormalizedFlatValueCovariance (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
      N F l w ω₁)
    {ν : V} (hν : ν ∈ normalizedStrip n l) :
    letI := D.adelicTopology
    let G := flatBorelFamily P (N w (F ν)) (-fun i => ν (w⁻¹ i))
    G ∈ S ω₁ ↔ IsArchimedeanSmooth P G := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hlevel, hlaw, hrat⟩ := hG ν hν
  refine ⟨fun h => h.1.2.1, fun hsmooth => ⟨⟨?_, hsmooth, hlevel, hlaw⟩, hrat⟩⟩
  exact continuous_of_archimedeanSmooth_of_hasFiniteLevel
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) hsmooth hlevel

end Langlands.KazhdanPatterson
