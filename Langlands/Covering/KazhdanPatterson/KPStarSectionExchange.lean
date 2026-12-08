import Langlands.Covering.KazhdanPatterson.KPWeylInversionMatrixContinuity
import Langlands.Covering.KazhdanPatterson.KPStarSectionDomination

/-!
# Exchange of the sum over the rational torus with the Jacquet integral

The Jacquet integral `kpJacquetIntegral` of a function `f` at `η` is the integral over `N(𝔸_K)` of
`Y ↦ f(η σ(P_{w₀})⁻¹ ñ(Y)) ψ̄(Y)`. If `∑_i ‖F(η_i x)‖` is bounded by a spherical weight whose
exponent minus `ρ` is dominant, the sum over `i` of the Jacquet integrands of `F` at `η_i` may be
integrated termwise. On the number field cover, for `f₀ = ∑_t f(σ(t) ·)` as in Kazhdan and
Patterson, *Metaplectic forms*, §II, with `f` a pure tensor whose local factors are `1` on the lifted
levels outside a finite set `S` of places and right invariant under the lifted levels away from `S`,
the Whittaker coefficient of the Eisenstein series of the flat deformation `f₀_ν` is the sum over
the rational torus modulo `kpRationalPowerCenterTorus` of the Jacquet integrals of `f_ν` at
`σ(diag t)`.
-/

noncomputable section

set_option autoImplicit false

universe u v w

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Global.PrimitiveAdelicHeight KTheory
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal ENNReal

attribute [local instance] trivialCoefficientAction

section Continuity

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

variable {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- The lift `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w Y)` of the element of `N_w(𝔸_K)`
with coordinates `Y` depends continuously on `Y`. -/
theorem continuous_borelUnipotentLift_weylInversionMatrix (w : Equiv.Perm (Fin r)) :
    Continuous fun Y : permutationInversions r w⁻¹ → Adeles K =>
      borelUnipotentLift U (weylInversionMatrix w Y) := by
  have hcol (j : Fin r) :
      Continuous fun X : Matrix (Fin r) (Fin r) (Adeles K) => borelColumnLift U X j := by
    refine (U.continuous_lift _).comp (continuous_ofAdd.comp ?_)
    refine continuous_pi fun a => continuous_pi fun b => ?_
    change Continuous fun X : Matrix (Fin r) (Fin r) (Adeles K) =>
      if (b : ℕ) = 0 then X (Fin.castLE j.isLt.le a) j else 0
    split_ifs
    · exact (continuous_apply j).comp (continuous_apply _)
    · exact continuous_const
  simp only [borelUnipotentLift, List.ofFn_eq_map]
  exact continuous_list_prod _ fun j _ => (hcol j.rev).comp (continuous_weylInversionMatrix w)

end Continuity

section Integral

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s)

/-- The Jacquet integral `∫ f(η s(P_{w₀})⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY` over all of `N(𝔸_K)`, for the
product measure `Measure.pi fun _ => μ` on the coordinates `Y` (the integral of
`kpJacquetIntegrand`). -/
def kpJacquetIntegral (μ : @Measure (Adeles K) (borel (Adeles K)))
    (ψ : AddChar (Adeles K) Circle) (f : E → ℂ) (η : E) : ℂ :=
  letI : MeasurableSpace (Adeles K) := borel _
  ∫ Y, kpJacquetIntegrand U ψ f η Y ∂(Measure.pi fun _ => μ)

end Integral

section Cover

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

/-- **Integrability of the spherical weight along the long Weyl element.** If `l` is dominant
(`IsKPEisensteinDominant l`), then `Y ↦ weight_{l+ρ}(p(σ(P_{w₀})⁻¹ ñ(Y)))` is integrable for the
product of a Haar measure of covolume one. -/
theorem integrable_iwasawaWeight_weylInversion [Finite A] (hμ : IsCovolumeOneAdeleHaar μ)
    {l : Fin r → ℝ} (hl : IsKPEisensteinDominant l) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    Integrable (fun Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → Adeles K =>
      iwasawaWeight K r (fun i => l i + borelRho r i) (kpNumberFieldAdelicProjection D
        ((σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
          borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
            (weylInversionMatrix Fin.revPerm Y)))) (Measure.pi fun _ => μ) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := D.adelic_isTopologicalGroup hOpen
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let p := kpNumberFieldAdelicProjection D
  have hp : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : p.ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ p.ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  set L := borelUnipotentSplitting hcent hpow hn hsurj
  have hlc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hlrat := borelUnipotentSplitting_rational hn hcent hpow U hsurj
  have hcompat : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  let e : Fin r → ℂ := fun i => ((l i + borelRho r i : ℝ) : ℂ)
  let φ := flatBorelFamily p (fun _ => (1 : ℂ)) e
  have hφnorm (x : D.cocycle.Extension) :
      ‖φ x‖ = iwasawaWeight K r (fun i => l i + borelRho r i) (p x) := by
    simp only [φ, flatBorelFamily_eq_borelIwasawaHeightCharacter, mul_one,
      norm_borelIwasawaHeightCharacter, e, Complex.ofReal_re]
  have hφc : Continuous φ := by
    have h := (continuous_flatBorelFamily hp
      (continuous_const : Continuous fun _ : D.cocycle.Extension => (1 : ℂ))).comp'
      (Continuous.prodMk_right (Y := D.cocycle.Extension) e)
    exact h
  have hφB : ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ x, φ (σ γ * x) = φ x :=
    fun γ hγ x => flatBorelFamily_rational_borel_mul hσ (fun _ _ _ => rfl) e hγ x
  have hlaw : IsBorelInducedLaw p U ⊥ bot_le 1 (fun _ => (1 : ℂ)) := by
    refine ⟨fun m x => ?_, fun _ _ _ => rfl⟩
    have hm1 : m = 1 := Subtype.ext (Subgroup.mem_bot.mp m.2)
    subst hm1
    simp only [OneMemClass.coe_one, one_mul, map_one, Units.val_one]
    rw [show (⟨1, one_mem _⟩ : borelPreimage p) = 1 from rfl, map_one]
    simp
  obtain ⟨-, hφu⟩ := isBorelInducedLaw_of_isFlatBorelFamily U bot_le bot_le hlaw
    (isFlatBorelFamily_flatBorelFamily p _) e
  have habs : HasSummableBorelMajorants σ φ := fun C hC =>
    exists_kpEisensteinSummableMajorant_of_sphericalBound D hOpen hπ σ hσ hl
      ⟨1, one_pos, fun x => by rw [hφnorm, one_mul]⟩ C hC
  have hint := (borelConstantTerm_genuineEisensteinSeries U L.val φ hφc μ hμ hcompat hlc hlrat
    hφB habs hn hcent hpow L.property hφu 1).1 Fin.revPerm
  refine hint.norm.congr (Eventually.of_forall fun Y => ?_)
  simp only [borelIntertwiningIntegrand, mul_one, hφnorm]
  rfl

/-- **Termwise integration of the Jacquet integrand.** Let `F` be continuous, `(η_i)` a countable
family in the cover and `l` dominant, and suppose that `∑_i ‖F(η_i x)‖ ≤ M weight_{l+ρ}(p(x))` for
a finite `M`. Then every Jacquet integrand of `F` at `η_i` is integrable, and the integral of their
sum is the sum of the Jacquet integrals. -/
theorem integral_tsum_kpJacquetIntegrand [Finite A] (hμ : IsCovolumeOneAdeleHaar μ)
    {l : Fin r → ℝ} (hl : IsKPEisensteinDominant l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    {F : D.cocycle.Extension → ℂ} (hF : @Continuous _ _ D.adelicTopology _ F)
    {ι : Type*} [Countable ι] (η : ι → D.cocycle.Extension)
    (hdom : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : D.cocycle.Extension,
      ∑' i, ‖F (η i * x)‖ₑ ≤ M * ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
        (kpNumberFieldAdelicProjection D x))) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    (∀ i, Integrable (kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
      F (η i)) (Measure.pi fun _ => μ)) ∧
    ∫ Y, ∑' i, kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ F (η i) Y
        ∂(Measure.pi fun _ => μ) =
      ∑' i, kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ F (η i) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have := adeles_secondCountableTopology K
  have := D.adelic_isTopologicalGroup hOpen
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨M, hM, hbound⟩ := hdom
  let η₀ := (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  let ñ := fun Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → Adeles K =>
    borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)
  have hñ : Continuous ñ := continuous_borelUnipotentLift_weylInversionMatrix U Fin.revPerm
  have hψY : Continuous fun Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ →
      Adeles K => ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) :=
    continuous_subtype_val.comp
      (hψ.comp (continuous_simpleRootEntrySum.comp (continuous_weylInversionMatrix _)).neg)
  have hcont (i : ι) : Continuous (kpJacquetIntegrand U ψ F (η i)) :=
    (hF.comp (continuous_const.mul hñ)).mul hψY
  have hterm (i : ι) (Y) : ‖kpJacquetIntegrand U ψ F (η i) Y‖ₑ = ‖F (η i * (η₀ * ñ Y))‖ₑ := by
    simp only [kpJacquetIntegrand, enorm_mul, mul_assoc]
    rw [← ofReal_norm (((ψ _ : Circle) : ℂ)), Circle.norm_coe, ENNReal.ofReal_one, mul_one]
  have hint := integrable_iwasawaWeight_weylInversion D hOpen hπ hA σ hσ μ hμ hl
  have hfin : ∫⁻ Y, ENNReal.ofReal (iwasawaWeight K r (fun i => l i + borelRho r i)
      (kpNumberFieldAdelicProjection D (η₀ * ñ Y))) ∂(Measure.pi fun _ => μ) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun Y =>
      (iwasawaWeight_pos K r _ _).le)).mp hint.hasFiniteIntegral).ne
  have hsum : ∑' i, ∫⁻ Y, ‖kpJacquetIntegrand U ψ F (η i) Y‖ₑ ∂(Measure.pi fun _ => μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun i => (hcont i).aemeasurable.enorm]
    refine ne_top_of_le_ne_top (?_ : ∫⁻ Y, M * ENNReal.ofReal (iwasawaWeight K r
      (fun i => l i + borelRho r i) (kpNumberFieldAdelicProjection D (η₀ * ñ Y)))
        ∂(Measure.pi fun _ => μ) ≠ ⊤) (lintegral_mono fun Y => ?_)
    · rw [lintegral_const_mul' _ _ hM]
      exact ENNReal.mul_ne_top hM hfin
    · simp only [hterm]
      exact hbound _
  refine ⟨fun i => ⟨(hcont i).aestronglyMeasurable, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (ENNReal.le_tsum (f := fun i => ∫⁻ Y, ‖kpJacquetIntegrand U ψ F (η i) Y‖ₑ
      ∂(Measure.pi fun _ => μ)) i) (lt_top_iff_ne_top.mpr hsum)
  · exact integral_tsum (fun i => (hcont i).aestronglyMeasurable) hsum

end Cover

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
/-- **The Whittaker coefficient as a sum of Jacquet integrals over the rational torus.** On the
number field cover, let `ω` be a quasicharacter as in `IsKPEisensteinCharacter` with real exponent
`l`, `f₀ ∈ 𝓕₀(ω)`, and `f` induced from a quasicharacter `ω'` of `H̃_{*,𝔸}` restricting to `ω`,
with `f₀(g) = ∑_t f(σ(diag t) g)` over the rational torus modulo `kpRationalPowerCenterTorus`.
Suppose that `f` is a pure tensor `∏ᶠ_v F_v` with `F_v = 1` on the lifted level for `v ∉ S` and
right invariant under the lifted levels away from `S`. If `l + Re ν` is dominant, every Jacquet
integrand of `f_ν` at `σ(diag t)` is integrable, and the Whittaker coefficient at `1` of the
Eisenstein series of the flat deformation `f₀_ν` is the sum over `t` of the Jacquet integrals of
`f_ν` at `σ(diag t)`. -/
theorem kpBorelWhittakerCoefficient_kpEisensteinSeries_eq_tsum_kpJacquetIntegral
    [CompactSpace (AdeleQuotient K)]
    [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
    [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    {σ : RationalGL K r →* (D₀).cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    {ω : kpPowerCenterPreimage D₀ c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D₀ c σ ε ω) (hl : IsKPEisensteinExponent D₀ c ω l)
    {H : ∀ v, Subgroup ((D₀).localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D₀ H)
    {hcH : kpPowerCenterPreimage D₀ c ≤ kpAdelicLocalProduct D₀ H}
    {hB : kpAdelicLocalProduct D₀ H ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)}
    {ω' : kpAdelicLocalProduct D₀ H →* ℂˣ}
    (hω' : ∀ m : kpPowerCenterPreimage D₀ c, ω' ⟨m, hcH m.2⟩ = ω m)
    {f₀ : (D₀).cocycle.Extension → ℂ} (hf₀ : f₀ ∈ kpEisensteinSections D₀ c σ hOpen hπ hA hσ ω)
    {f : (D₀).cocycle.Extension → ℂ}
    (hf : f ∈ (letI := (D₀).adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D₀)
        (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) (kpAdelicLocalProduct D₀ H) hB ω'))
    (hsum : ∀ g, f₀ g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ,
      f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g))
    (S : Finset (NumberFieldPlace K)) (F : ∀ v, ((D₀).localCocycle v).Extension → ℂ)
    (hF1 : ∀ v ∉ S, ∀ k ∈ (D₀).liftedLevel v, F v k = 1)
    (hpure : ∀ x : (D₀).RestrictedLocalCovers, f ((D₀).coverMap x) = ∏ᶠ v, F v (x v))
    (hlevel : ∀ y ∈ (D₀).liftedLevelAway (S : Set (NumberFieldPlace K)), ∀ g, f (g * y) = f g)
    {ν : Fin r → ℂ} (hν : IsKPEisensteinDominant fun i => l i + (ν i).re)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) :
    letI := (D₀).adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    (∀ τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ,
      Integrable (kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν)
        (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ))))
        (Measure.pi fun _ => μ)) ∧
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D₀ σ (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f₀ ν)) 1 =
      ∑' τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ,
        kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D₀ hOpen hπ σ hA hσ) μ ψ
          (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν)
          (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ))) := by
  let := (D₀).adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := numberField_countable K
  have : Countable Kˣ := Function.Injective.countable fun _ _ h => Units.ext h
  have : Countable ((Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ) :=
    (QuotientGroup.mk_surjective (s := kpRationalPowerCenterTorus D₀ c σ)).countable
  obtain ⟨-, hW⟩ := kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily D₀ c hOpen hπ
    hA σ hσ μ hμ hω hl hf₀ (isFlatBorelFamily_flatBorelFamily _ _) hν ψ hψ hψK hψ1
  obtain ⟨M, hM, hbound⟩ := exists_tsum_enorm_flatBorelFamily_le_of_pureTensor hζ c hc ρ hJ s hs
    hcoeff hOpen hπ hA hσ hε hω.2.1 hl hH hω' hf S F hF1 hpure hlevel
  have hp : Continuous (kpNumberFieldAdelicProjection D₀) :=
    kpNumberFieldAdelicProjection_continuous D₀ hOpen hπ
  have hFc : Continuous (flatBorelFamily (kpNumberFieldAdelicProjection D₀) f ν) := by
    have h := (continuous_flatBorelFamily hp hf.1).comp'
      (Continuous.prodMk_right (Y := (D₀).cocycle.Extension) ν)
    exact h
  obtain ⟨hint, heq⟩ := integral_tsum_kpJacquetIntegrand D₀ hOpen hπ hA σ hσ μ hμ hν ψ hψ hFc
    (fun τ : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D₀ c σ =>
      σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out τ)))
    ⟨M, hM, fun x => hbound ν x⟩
  refine ⟨hint, ?_⟩
  rw [hW, ← heq]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp only [kpJacquetIntegrand]
  rw [flatBorelFamily_eq_tsum_rational_borel_mul hσ _
    (fun τ => diagonalMatrixUnits_mem_singletons_parabolic _) (hsum _) ν, ← tsum_mul_right]
  simp only [one_mul, mul_assoc]

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
