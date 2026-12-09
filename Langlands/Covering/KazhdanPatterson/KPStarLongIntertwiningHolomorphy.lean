import Langlands.Covering.KazhdanPatterson.KPSectionIntertwiningMajorant
import Langlands.Covering.KazhdanPatterson.KPStarSectionExchange
import Langlands.Covering.KazhdanPatterson.KPSectionAverageTorus
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw

/-!
# Absolute convergence and parameter holomorphy for star intertwining integrals

A continuous section bounded by the spherical weight of a dominant exponent has an
absolutely convergent intertwining integral at every evaluation point. For a flat
family with absolute convergence in the dominant chamber, bounds from the vertices
of a real parameter box give holomorphy after height normalization. For pure tensors
in the star realization, the identity coset in the rational torus norm sum supplies
the required spherical bound.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Metric NumberField KTheory
open Langlands.Analysis.SeveralComplex Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u w

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The parameters for which the flat intertwining integrand is absolutely integrable
for the given Weyl element and evaluation point. -/
def kpFlatIntertwiningAbsoluteConvergenceSet
    (f : D.cocycle.Extension → ℂ) (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) :
    Set (Fin r → ℂ) :=
  letI := D.adelicTopology
  letI : MeasurableSpace (Adeles K) := borel (Adeles K)
  {ν | Integrable (borelIntertwiningIntegrand
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w
    (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g) (Measure.pi fun _ => μ)}

/-- A continuous function with a bound by the spherical weight of a dominant exponent
is integrable along each Weyl unipotent orbit. -/
theorem integrable_borelIntertwiningIntegrand_of_sphericalBound
    (hμ : IsCovolumeOneAdeleHaar μ) {l : Fin r → ℝ} (hl : IsKPEisensteinDominant l)
    {f : D.cocycle.Extension → ℂ} (hf : @Continuous _ _ D.adelicTopology _ f)
    {M : ℝ} (hbound : ∀ x, ‖f x‖ ≤ M * iwasawaWeight K r (fun i => l i + borelRho r i)
      (kpNumberFieldAdelicProjection D x))
    (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    Integrable (borelIntertwiningIntegrand
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w f g) (Measure.pi fun _ => μ) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have := adeles_secondCountableTopology K
  have := D.adelic_isTopologicalGroup hOpen
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let p := kpNumberFieldAdelicProjection D
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : p.ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ p.ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow hn hsurj
  have hL : IsCompatibleBorelLift U L.val :=
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hint := integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_comp
    U L.val hL L.property l hl μ hμ w g
  have hcont : Continuous (borelIntertwiningIntegrand U w f g) :=
    hf.comp ((continuous_const.mul (continuous_borelUnipotentLift_weylInversionMatrix U w)).mul
      continuous_const)
  refine (hint.norm.const_mul M).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
  simpa only [borelIntertwiningIntegrand, Function.comp_apply, kpEisensteinSphericalWeight,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (iwasawaWeight_pos K r _ _).le] using
    hbound ((σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix w Y) * g)

/-- The dominant chamber is contained in the absolute convergence set of a flat
family through a continuous function with a spherical bound. -/
theorem kpEisensteinConvergenceSet_subset_kpFlatIntertwiningAbsoluteConvergenceSet
    (hμ : IsCovolumeOneAdeleHaar μ) {l : Fin r → ℝ} {f : D.cocycle.Extension → ℂ}
    (hf : @Continuous _ _ D.adelicTopology _ f) (hbound : HasKPEisensteinSphericalBound D l f)
    (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) :
    kpEisensteinConvergenceSet l ⊆ kpFlatIntertwiningAbsoluteConvergenceSet
      D hOpen hπ hA σ hσ μ f w g := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  intro ν hν
  let p := kpNumberFieldAdelicProjection D
  let F := flatBorelFamily p f ν
  let l' : Fin r → ℝ := fun i => l i + (ν i).re
  change Integrable (borelIntertwiningIntegrand
    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w F g) (Measure.pi fun _ => μ)
  have hF : HasKPEisensteinSphericalBound D l' F :=
    HasKPEisensteinSphericalBound.flatBorelFamily D hbound ν
  obtain ⟨M, -, hM⟩ := hF
  have hdom : IsKPEisensteinDominant l' := hν
  have hp : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hcont : Continuous F := by
    change Continuous ((fun z : (Fin r → ℂ) × D.cocycle.Extension =>
        flatBorelFamily p f z.1 z.2) ∘ fun x => (ν, x))
    exact (continuous_flatBorelFamily (p := p) (f := f) hp hf).comp
      (continuous_const.prodMk continuous_id)
  exact integrable_borelIntertwiningIntegrand_of_sphericalBound D hOpen hπ hA σ hσ μ hμ
    (l := l') hdom (f := F) hcont (M := M) hM w g

/-- Absolute integrability on the dominant chamber implies holomorphy of the
height-normalized intertwining integral of a flat family. -/
theorem differentiableOn_kpNormalizedIntertwining_flatBorelFamily_of_integrable
    {l : Fin r → ℝ} (f : D.cocycle.Extension → ℂ) (w : Equiv.Perm (Fin r))
    (g : D.cocycle.Extension)
    (hint : kpEisensteinConvergenceSet l ⊆ kpFlatIntertwiningAbsoluteConvergenceSet
      D hOpen hπ hA σ hσ μ f w g) :
    DifferentiableOn ℂ (fun ν => kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) ν g)
      (kpEisensteinConvergenceSet l) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let p := kpNumberFieldAdelicProjection D
  let G := fun ν => borelIntertwiningIntegrand U w (flatBorelFamily p f ν) g
  have hG (ν : Fin r → ℂ) (hν : ν ∈ kpEisensteinConvergenceSet l) :
      Integrable (G ν) (Measure.pi fun _ => μ) := hint hν
  have hI : DifferentiableOn ℂ (fun ν => ∫ Y, G ν Y ∂(Measure.pi fun _ => μ))
      (kpEisensteinConvergenceSet l) := by
    refine differentiableOn_integral_of_locally_integrable_bound (Measure.pi fun _ => μ) G
      (fun Y => (isFlatBorelFamily_flatBorelFamily p f).differentiable _) ?_
    intro ν₀ hν₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_kpEisensteinConvergenceSet l) ν₀ hν₀
    have hδ : 0 < ε / 2 := by positivity
    have hvert (x : Fin r → Bool) : borelBoxVertex ν₀ (ε / 2) x ∈ kpEisensteinConvergenceSet l :=
      hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hδ.le x).trans_lt (by linarith)))
    refine ⟨ε / 2, hδ, fun Y => ∑ x : Fin r → Bool, ‖G (borelBoxVertex ν₀ (ε / 2) x) Y‖,
      integrable_finsetSum _ fun x _ => (hG _ (hvert x)).norm, fun ν hν => ⟨?_, fun Y => ?_⟩⟩
    · exact (hG ν (hball (ball_subset_ball (by linarith) hν))).aestronglyMeasurable
    · exact norm_flatBorelFamily_le_sum_vertices p f ν₀ (abs_re_sub_le_of_mem_ball hν) _
  have hheight : Differentiable ℂ (fun ν : Fin r → ℂ => borelHeightCharacter
      (-fun i => ν (w⁻¹ i)) (exists_isBorelIwasawaDiagonal (p g)).choose) :=
    (differentiable_borelHeightCharacter _).comp
      (differentiable_pi.2 fun i => differentiable_apply (w⁻¹ i)).neg
  exact hheight.differentiableOn.mul hI

end General

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
/-- A star section given by a pure tensor with normalized spherical factors away from
a finite place set has a spherical bound. -/
theorem hasKPEisensteinSphericalBound_of_star_pureTensor
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1) {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {l : Fin r → ℝ}
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    (hωε : ∀ a, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ = ε a)
    (hl : IsKPEisensteinExponent D₀ c ω l)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : IsKPStarCharacter D₀ c σ (kpAdelicLocalProduct D₀ H) hcH ω ω')
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)), ∀ g, f (g * y) = f g) :
    HasKPEisensteinSphericalBound D₀ l f := by
  let := (D₀).adelicTopology
  let p := kpNumberFieldAdelicProjection D₀
  let U := kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ
  obtain ⟨M, hM, hsum⟩ := exists_kpRationalTorusNormSum_le_of_pureTensor
    hζ c hc ρ hJ s hs hcoeff hOpen hπ hA hσ hε hωε hl hH (hcH := hcH) hω'.2.1 hf S F hF1 hpure hlevel
  let Q := (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ
  let t : Fin r → Kˣ := Quotient.out (1 : Q)
  have ht : t ∈ kpRationalPowerCenterTorus D₀ c σ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']
  let m : kpAdelicLocalProduct D₀ H :=
    ⟨σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t), hcH ht⟩
  have htor := ((mem_borelInducedFunctions p U _ hB ω' f).mp hf).2.2.2.1
  have hδ : borelHalfModulus p ⟨m, hB m.2⟩ = 1 :=
    borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _)
  have htranslate (x : (D₀).cocycle.Extension) : f (m * x) = f x := by
    rw [htor m x, hω'.2.2 t m rfl, hδ, Units.val_one, one_mul, one_mul]
  refine ⟨max 1 M.toReal, zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  have hpos := (iwasawaWeight_pos K r (fun i => l i + borelRho r i) (p x)).le
  have hle : ‖f x‖ₑ ≤
      M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i) (p x)) := by
    rw [← htranslate x]
    exact (ENNReal.le_tsum (f := fun q : Q =>
      ‖f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x)‖ₑ) 1).trans
      (hsum x)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top) hle
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
