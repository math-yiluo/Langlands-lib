import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUnfoldingProof

/-!
# The unfolding of the Whittaker coefficient for the members of a flat family

For a flat family `F` through a section `f ∈ 𝓕₀(ω)` with real exponent `l` and a parameter `ν`
with `l + Re ν` in the dominant range, the Jacquet integrand of `F ν` over the long Weyl element is
integrable and the Whittaker coefficient of the Eisenstein series `E(·, F ν)` at `1` is its Jacquet
integral.
-/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic

universe u v w

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

section Integrand

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}
  (U : UnipotentLiftFamily p s)

/-- The integrand `Y ↦ f(η s(P_{w₀})⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1})` of the Jacquet integral
`kpPlaceSetWhittakerIntegral`, on the coordinates `Y` of `N(𝔸_K)` (the positions `i < j`), with
`ñ(Y) = borelUnipotentLift U (weylInversionMatrix w₀ Y)` and `w₀ = Fin.revPerm`. -/
def kpJacquetIntegrand (ψ : AddChar (Adeles K) Circle) (f : E → ℂ) (η : E)
    (Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → Adeles K) : ℂ :=
  f (η * (s (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
      borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)) *
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)

/-- `kpPlaceSetWhittakerIntegral` is the set integral of `kpJacquetIntegrand`. -/
theorem kpPlaceSetWhittakerIntegral_eq_setIntegral (μ : @Measure (Adeles K) (borel (Adeles K)))
    (ψ : AddChar (Adeles K) Circle) (G : Set E) (f : E → ℂ) (η : E) :
    letI : MeasurableSpace (Adeles K) := borel _
    kpPlaceSetWhittakerIntegral U μ ψ G f η =
      ∫ Y in {Y | borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y) ∈ G},
        kpJacquetIntegrand U ψ f η Y ∂(Measure.pi fun _ => μ) :=
  rfl

end Integrand

section RationalTorus

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]

omit [NumberField K] in
/-- Rational diagonal matrices lie in the rational Borel subgroup. -/
theorem diagonalMatrixUnits_mem_singletons_parabolic (t : Fin r → Kˣ) :
    GroupScheme.GeneralLinear.diagonalMatrixUnits K t ∈ (BlockShape.singletons r).parabolic K := by
  rw [BlockShape.singletons_mem_parabolic_iff,
    GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  exact Matrix.blockTriangular_diagonal _

/-- The flat deformation commutes with sums of left translates by lifts of rational Borel
elements: if `f₀(g) = ∑' i, f(s(γᵢ) g)` with every `γᵢ` in the rational Borel subgroup, then
`f₀_ν(g) = ∑' i, f_ν(s(γᵢ) g)`, because the Iwasawa height is invariant under the rational
Borel subgroup. No summability is needed. -/
theorem flatBorelFamily_eq_tsum_rational_borel_mul {ι : Type*} {p : E →* AdelicGL K r}
    {s : RationalGL K r →* E} (hs : ∀ γ, p (s γ) = AdelicGL.rational K r γ)
    (γ : ι → RationalGL K r) (hγ : ∀ i, γ i ∈ (BlockShape.singletons r).parabolic K)
    {f₀ f : E → ℂ} {g : E} (h : f₀ g = ∑' i, f (s (γ i) * g)) (ν : Fin r → ℂ) :
    flatBorelFamily p f₀ ν g = ∑' i, flatBorelFamily p f ν (s (γ i) * g) := by
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, h, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, hs,
    borelIwasawaHeightCharacter_rational_mul ν (p g) (hγ i)]

end RationalTorus

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- **The Whittaker coefficient of a flat family in the range of convergence.** For a finite
coefficient group, a quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` with real exponent `l`, a section
`f ∈ 𝓕₀(ω)`, the flat family `F` through `f`, a parameter `ν` with `l + Re ν` in the dominant
range, a Haar measure `μ` on `𝔸_K` of covolume one and a nontrivial continuous character `ψ` of
`𝔸_K` trivial on `K`: the function `Y ↦ F ν (s(P_{w₀})⁻¹ ñ(Y))` is integrable, and the Whittaker
coefficient of the Eisenstein series `E(·, F ν)` at `1` is the integral of the Jacquet integrand
`kpJacquetIntegrand` of `F ν` at `η = 1`. -/
theorem kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily [Finite A]
    [CompactSpace (AdeleQuotient K)]
    (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    Integrable (fun Y : permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹ → Adeles K =>
      F ν ((σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
        borelUnipotentLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ)
          (weylInversionMatrix Fin.revPerm Y))) (Measure.pi fun _ => μ) ∧
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (F ν)) 1 =
      ∫ Y, kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ (F ν) 1 Y
        ∂(Measure.pi fun _ => μ) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := D.adelic_isTopologicalGroup hOpen
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hint := (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ
    hω hl hf hF hν 1).1 Fin.revPerm
  obtain rfl := hF.eq_flatBorelFamily
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hp : Continuous (kpNumberFieldAdelicProjection D) :=
    kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := borelUnipotentSplitting hcent hpow hn hsurj
  have hlc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hlrat := borelUnipotentSplitting_rational hn hcent hpow U hsurj
  have hcompat : IsCompatibleBorelLift U L.val :=
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hfB := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  have habs := hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf hν
  have hf' := hf
  obtain ⟨⟨hfc, -, -, hlaw⟩, -⟩ := hf'
  have hFc : Continuous (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) := by
    have h := (continuous_flatBorelFamily hp hfc).comp'
      (Continuous.prodMk_right (Y := D.cocycle.Extension) ν)
    exact h
  have hFB : ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ e,
      flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ γ * e) =
        flatBorelFamily (kpNumberFieldAdelicProjection D) f ν e :=
    fun γ hγ e => flatBorelFamily_rational_borel_mul hσ hfB ν hγ e
  obtain ⟨-, hFu⟩ := isBorelInducedLaw_of_isFlatBorelFamily U
    (kpPowerCenterPreimage_le_borelPreimage D c) (kpPowerCenterPreimage_le_borelTorusPreimage D c)
    hlaw (isFlatBorelFamily_flatBorelFamily _ f) ν
  refine ⟨hint.congr (Eventually.of_forall fun Y => ?_), ?_⟩
  · simp only [borelIntertwiningIntegrand, mul_one]
  · refine (borelWhittakerCoefficient_genuineEisensteinSeries U L.val _ hFc μ hμ hcompat hlc hlrat
      hFB habs hn hcent hpow L.property hFu ψ hψ hψK hψ1 1).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only [kpJacquetIntegrand, borelIntertwiningIntegrand, mul_one, one_mul]
    rfl

end Langlands.KazhdanPatterson
