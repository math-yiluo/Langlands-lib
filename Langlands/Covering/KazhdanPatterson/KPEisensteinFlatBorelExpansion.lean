import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelExpansion
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw
import Langlands.Covering.GenuineBorelIwasawaHeight

/-!
# The Borel expansion of the Kazhdan–Patterson Eisenstein series of a flat family

For a flat family `F` through a section `f ∈ 𝓕₀(ω)` with real exponent `l`, and every `ν ∈ ℂʳ` with
`l + Re ν` in the dominant range, the intertwining integrands of `F ν` are integrable and the Borel
constant term of the Eisenstein series of `F ν` is `∑_w I_w (F ν)`.
-/
noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField Topology
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Covering.GenuineAutomorphic
open scoped NNReal

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private theorem iwasawaNorm_coe_pos (i : Fin r) (g : AdelicGL K r) :
    0 < (((iwasawaNorm K r i g : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm K r i g).ne_zero)

/-- `iwasawaWeight` is multiplicative in the exponent. -/
theorem iwasawaWeight_add (s s' : Fin r → ℝ) (g : AdelicGL K r) :
    iwasawaWeight K r (s + s') g = iwasawaWeight K r s g * iwasawaWeight K r s' g := by
  simp only [iwasawaWeight, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Real.rpow_add (iwasawaNorm_coe_pos i g) _ _

/-- The norm of the complex Iwasawa height character at `ν` is the Iwasawa weight of `Re ν`. -/
theorem norm_borelIwasawaHeightCharacter (ν : Fin r → ℂ) (g : AdelicGL K r) :
    ‖borelIwasawaHeightCharacter ν g‖ = iwasawaWeight K r (fun i => (ν i).re) g := by
  rw [borelIwasawaHeightCharacter, Complex.norm_exp, Complex.re_sum, Real.exp_sum, iwasawaWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.re_ofReal_mul, Real.rpow_def_of_pos (iwasawaNorm_coe_pos i g)]

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The parameters `ν ∈ ℂʳ` for which the Eisenstein series of the flat family through a section
with real exponent `l` converges absolutely: `l + Re ν` lies in the dominant range of
`IsKPEisensteinDominant`. -/
def kpEisensteinConvergenceSet {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | IsKPEisensteinDominant fun i => l i + (ν i).re}

theorem isOpen_kpEisensteinConvergenceSet {r : ℕ} (l : Fin r → ℝ) :
    IsOpen (kpEisensteinConvergenceSet l) := by
  have h : kpEisensteinConvergenceSet l = ⋂ i : Fin r, ⋂ j : Fin r,
      {ν : Fin r → ℂ | j.val = i.val + 1 → 1 < l i + (ν i).re - (l j + (ν j).re)} := by
    ext ν
    simp only [kpEisensteinConvergenceSet, IsKPEisensteinDominant, Set.mem_ofPred_eq,
      Set.mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : j.val = i.val + 1
  · simp only [hij, forall_const]
    exact isOpen_lt continuous_const (by fun_prop)
  · simp only [hij, false_implies, Set.ofPred_true, isOpen_univ]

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

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The spherical bound passes to the members of a flat family, with the exponent shifted by
`Re ν`. -/
theorem HasKPEisensteinSphericalBound.flatBorelFamily {l : Fin r → ℝ}
    {f : D.cocycle.Extension → ℂ} (hf : HasKPEisensteinSphericalBound D l f) (ν : Fin r → ℂ) :
    HasKPEisensteinSphericalBound D (fun i => l i + (ν i).re)
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) := by
  obtain ⟨M, hM, hbound⟩ := hf
  refine ⟨M, hM, fun x => ?_⟩
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, norm_mul,
    norm_borelIwasawaHeightCharacter]
  have hsum : (fun i => l i + (ν i).re + borelRho r i) =
      (fun i => l i + borelRho r i) + fun i => (ν i).re := by
    funext i
    simp only [Pi.add_apply]
    ring
  rw [hsum, iwasawaWeight_add]
  have hw := (iwasawaWeight_pos K r (fun i => (ν i).re) (kpNumberFieldAdelicProjection D x)).le
  calc _ ≤ iwasawaWeight K r (fun i => (ν i).re) (kpNumberFieldAdelicProjection D x) *
        (M * iwasawaWeight K r (fun i => l i + borelRho r i) (kpNumberFieldAdelicProjection D x)) :=
        mul_le_mul_of_nonneg_left (hbound x) hw
    _ = _ := by ring

/-- For `ν ∈ kpEisensteinConvergenceSet l`, the member `F ν` of the flat family through a section
`f ∈ 𝓕₀(ω)` with real exponent `l` has summable majorants of the Eisenstein terms, uniform on
compact sets. -/
theorem hasSummableBorelMajorants_flatBorelFamily {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l) :
    letI := D.adelicTopology
    HasSummableBorelMajorants σ (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) :=
  fun C hC => exists_kpEisensteinSummableMajorant_of_sphericalBound D hOpen hπ σ hσ hν
    ((kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl
      hf).flatBorelFamily D ν) C hC

/-- **The Borel expansion of a flat family in the range of convergence.** For a finite coefficient
group, a quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` with real exponent `l`, a section `f ∈ 𝓕₀(ω)`, the
flat family `F` through `f`, a parameter `ν` with `l + Re ν` in the dominant range, and a Haar
measure `μ` on `𝔸_K` of covolume one: every intertwining integrand of `F ν` at `g` is integrable,
and the Borel constant term of the Eisenstein series `E(·, F ν)` at `g` is
`∑_{w ∈ S_r} I_w (F ν) (g)`. -/
theorem kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l) (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    (∀ w : Equiv.Perm (Fin r), Integrable
      (borelIntertwiningIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w (F ν) g)
      (Measure.pi fun _ => μ)) ∧
    kpBorelConstantTerm D hOpen hπ hA σ hσ (kpEisensteinSeries D σ (F ν)) g =
      ∑ w : Equiv.Perm (Fin r), borelIntertwiningIntegral
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w (F ν) g := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := D.adelic_isTopologicalGroup hOpen
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  obtain rfl := hF.eq_flatBorelFamily
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hp : Continuous (kpNumberFieldAdelicProjection D) :=
    kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  set L := borelUnipotentSplitting hcent hpow hn hsurj
  have hlc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hlrat := borelUnipotentSplitting_rational hn hcent hpow U hsurj
  have hcompat : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hfB := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  have habs := hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ hω hl hf hν
  obtain ⟨⟨hfc, -, -, hlaw⟩, -⟩ := hf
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
    hlaw hF ν
  exact borelConstantTerm_genuineEisensteinSeries U L.val _ hFc μ hμ hcompat hlc hlrat hFB habs
    hn hcent hpow L.property hFu g

end Langlands.KazhdanPatterson
