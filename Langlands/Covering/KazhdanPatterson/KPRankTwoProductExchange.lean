import Langlands.Covering.KazhdanPatterson.KPRankTwoProductSupport

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.RankTwoProduct

open Filter _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear KTheory
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.AdelicBlockDeterminantCharacter (parabolicHalfCharacter)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped ENNReal
attribute [local instance] trivialCoefficientAction
universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : rootsOfUnity n K, a ^ n = 1) (σ : RationalGL K 2 →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)

local notation "P" => kpNumberFieldAdelicProjection D
local notation "U₀" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "E" => D.cocycle.Extension
local notation "Q" => (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits K

def Bound (F : E → ℂ) (l : Fin 2 → ℝ) : Prop :=
  ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ g : E, kpRationalTorusNormSum D 0 σ F g ≤
    M * ENNReal.ofReal (iwasawaWeight K 2 (fun i => l i + borelRho 2 i) (P g))

theorem bound_flat (hd : TameCenter D)
    (hle : torusScalarPowerSubgroup (U := Kˣ) 0 n 2 ≤ kpRationalPowerCenterTorus D 0 σ)
    {ε : rootsOfUnity n K →* ℂˣ} (hε : Function.Injective ε)
    {ω : kpPowerCenterPreimage D 0 →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D 0 σ ε ω) (hl : IsKPEisensteinExponent D 0 ω l)
    (S : Finset (FinitePlace K)) {hc : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S}
    {hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage P}
    {ω' : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ}
    (hω' : ∀ m : kpPowerCenterPreimage D 0, ω' ⟨m, hc m.2⟩ = ω m)
    {f : E → ℂ} (hf : f ∈ (letI := D.adelicTopology;
      borelInducedFunctions P U₀ (kpRankTwoWhittakerAdelicTorus D S) hB ω'))
    (T : Finset (NumberFieldPlace K))
    (hlevel : ∀ k ∈ D.liftedLevelAway (T : Set (NumberFieldPlace K)), ∀ g, f (g * k) = f g)
    (ν : Fin 2 → ℂ) : Bound D σ (flatBorelFamily P f ν) (fun i => l i + (ν i).re) ∧
      (∀ (a : rootsOfUnity n K) (e : E), f (inl D.cocycle a * e) = (ε a : ℂ) * f e) := by
  let := D.adelicTopology
  obtain ⟨_, _, _, htor, _⟩ := (mem_borelInducedFunctions P U₀ _ _ ω' f).mp hf
  have hgen (a : rootsOfUnity n K) (e : E) :
      f (inl D.cocycle a * e) = (ε a : ℂ) * f e := by
    let m : kpPowerCenterPreimage D 0 := ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D 0 a⟩
    let mB : borelPreimage P := ⟨m, hB (hc m.2)⟩
    have hm : (P).subgroupComap _ mB = 1 := Subtype.ext (kpNumberFieldAdelicProjection_inl D a)
    have hmod : borelHalfModulus P mB = 1 := by
      change (parabolicHalfCharacter K (BlockShape.singletons 2)).toMonoidHom ((P).subgroupComap _ mB) = 1
      rw [hm, map_one]
    change f ((m : E) * e) = _
    rw [htor ⟨m, hc m.2⟩ e, hω' m, hω.2.1 a,
      show borelHalfModulus P ⟨m, hB (hc m.2)⟩ = 1 from hmod]
    simp
  refine ⟨?_, hgen⟩
  have hfin := finite_support D hd σ hσ hle S T ε hε f hgen
    (fun z hz => ⟨_, htor ⟨z,hz⟩⟩) hlevel
  obtain ⟨M, hM, hbound⟩ := exists_kpRationalTorusNormSum_le_iwasawaWeight D 0 hc hB hA hOpen hπ
    σ hσ hω' hl hf hfin
  refine ⟨M, hM, fun x => ?_⟩
  rw [kpRationalTorusNormSum, tsum_enorm_flatBorelFamily_eq D 0 σ hσ f ν x]
  calc
    _ ≤ ENNReal.ofReal (iwasawaWeight K 2 (fun i => (ν i).re) (P x)) *
        (M * ENNReal.ofReal (iwasawaWeight K 2 (fun i => l i + borelRho 2 i) (P x))) := by
      gcongr
      exact hbound x
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (iwasawaWeight_pos K 2 _ _).le,
        ← Langlands.Covering.GenuineAutomorphic.iwasawaWeight_add]
      congr 3
      funext i
      simp only [Pi.add_apply]
      ring

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem bound_translate {F : E → ℂ} {l : Fin 2 → ℝ} (hb : Bound D σ F l) (x : E) :
    Bound D σ (fun g => F (g * x)) l := by
  obtain ⟨M,hM,h⟩ := hb
  obtain ⟨N,hN,hN'⟩ := exists_iwasawaWeight_mul_le_of_isCompact K 2
    (fun i => l i + borelRho 2 i) (isCompact_singleton (x := P x))
  refine ⟨M * ENNReal.ofReal N, ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top, fun g => ?_⟩
  simp only [kpRationalTorusNormSum, mul_assoc]
  refine (h (g * x)).trans ?_
  rw [map_mul, ← ENNReal.ofReal_mul hN.le]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hN' _ _ rfl)) _

variable (m : @Measure (Adeles K) (borel _))

include hσ in
omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
theorem bound_single {F : E → ℂ} {l : Fin 2 → ℝ} (hb : Bound D σ F l) (t : Fin 2 → Kˣ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ g : E, ∑' _ : Unit, ‖F (σ (diag t) * g)‖ₑ ≤
      M * ENNReal.ofReal (iwasawaWeight K 2 (fun i => l i + borelRho 2 i) (P g)) := by
  obtain ⟨M,hM,h⟩ := hb
  refine ⟨M,hM,fun g => ?_⟩
  let q : Q := 1
  let a := (Quotient.out q)⁻¹ * t
  have hu : σ (diag (Quotient.out q)) * (σ (diag a) * g) = σ (diag t) * g := by
    rw [← mul_assoc, ← map_mul, ← map_mul, show Quotient.out q * a = t from mul_inv_cancel_left _ _]
  have he (s : Fin 2 → ℝ) : iwasawaWeight K 2 s (P (σ (diag a) * g)) = iwasawaWeight K 2 s (P g) := by
    have H := congrArg norm (borelIwasawaHeightCharacter_rational_mul (fun i => (s i : ℂ)) (P g)
      (diagonalMatrixUnits_mem_singletons_parabolic a))
    rw [map_mul, hσ]
    simpa only [norm_borelIwasawaHeightCharacter, Complex.ofReal_re] using H
  rw [tsum_fintype, Fintype.sum_unique, ← hu, ← he]
  exact (ENNReal.le_tsum (f := fun i : Q => ‖F (σ (diag (Quotient.out i)) * (σ (diag a) * g))‖ₑ)
    q).trans (h _)

theorem integrable_jacquet (hm : IsCovolumeOneAdeleHaar m)
    {l : Fin 2 → ℝ} (hl : IsKPEisensteinDominant l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    {F : E → ℂ} (hF : @Continuous _ _ D.adelicTopology _ F) (hb : Bound D σ F l)
    (x : E) (t : Fin 2 → Kˣ) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    Integrable (kpJacquetIntegrand U₀ ψ (fun g => F (g * x)) (σ (diag t))) (Measure.pi fun _ => m) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  have hFc : Continuous fun g => F (g * x) := hF.comp (continuous_id.mul continuous_const)
  exact (integral_tsum_kpJacquetIntegrand D hOpen hπ hA σ hσ m hm hl ψ hψ hFc
    (fun _ : Unit => σ (diag t)) (bound_single D σ hσ (bound_translate D σ hb x) t)).1 ()

theorem unfold_at [CompactSpace (AdeleQuotient K)] (hm : IsCovolumeOneAdeleHaar m)
    {ε : rootsOfUnity n K →* ℂˣ} {ω : kpPowerCenterPreimage D 0 →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D 0 σ ε ω) (hl : IsKPEisensteinExponent D 0 ω l)
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D 0 σ hOpen hπ hA hσ ω)
    {ν : Fin 2 → ℂ} (hν : IsKPEisensteinDominant fun i => l i + (ν i).re)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) (x : E) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    borelWhittakerCoefficient U₀ ψ (kpEisensteinSeries D σ (flatBorelFamily P f ν)) x =
      ∫ Y, kpJacquetIntegrand U₀ ψ (fun g => flatBorelFamily P f ν (g * x)) 1 Y
        ∂(Measure.pi fun _ => m) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := D.adelic_isTopologicalGroup hOpen
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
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
  have hfB := kpEisensteinSectionsBorelInvariance K n 2 (rootsOfUnity n K) D 0 hOpen hπ hA σ hσ ω f hf
  have habs := hasSummableBorelMajorants_flatBorelFamily D 0 hOpen hπ hA σ hσ hω hl hf hν
  have hf' := hf
  obtain ⟨⟨hfc, -, -, hlaw⟩, -⟩ := hf'
  have hFc : Continuous (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) := by
    have h := (continuous_flatBorelFamily hp hfc).comp'
      (Continuous.prodMk_right (Y := D.cocycle.Extension) ν)
    exact h
  have hFB : ∀ γ ∈ (BlockShape.singletons 2).parabolic K, ∀ e,
      flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ γ * e) =
        flatBorelFamily (kpNumberFieldAdelicProjection D) f ν e :=
    fun γ hγ e => flatBorelFamily_rational_borel_mul hσ hfB ν hγ e
  obtain ⟨-, hFu⟩ := isBorelInducedLaw_of_isFlatBorelFamily U
    (kpPowerCenterPreimage_le_borelPreimage D 0) (kpPowerCenterPreimage_le_borelTorusPreimage D 0)
    hlaw (isFlatBorelFamily_flatBorelFamily _ f) ν
  refine (borelWhittakerCoefficient_genuineEisensteinSeries U L.val _ hFc m hm hcompat hlc hlrat
    hFB habs hn hcent hpow L.property hFu ψ hψ hψK hψ1 x).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp only [kpJacquetIntegrand, borelIntertwiningIntegrand, one_mul]
  rfl

theorem exchange [CompactSpace (AdeleQuotient K)] (hm : IsCovolumeOneAdeleHaar m)
    {ε : rootsOfUnity n K →* ℂˣ} {ω : kpPowerCenterPreimage D 0 →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D 0 σ ε ω) (hl : IsKPEisensteinExponent D 0 ω l)
    {f₀ : E → ℂ} (hf₀ : f₀ ∈ kpEisensteinSections D 0 σ hOpen hπ hA hσ ω)
    {f : E → ℂ} (hsum : ∀ g, f₀ g = ∑' q : Q, f (σ (diag (Quotient.out q)) * g))
    {ν : Fin 2 → ℂ} (hν : IsKPEisensteinDominant fun i => l i + (ν i).re)
    (hF : @Continuous _ _ D.adelicTopology _ (flatBorelFamily P f ν))
    (hb : Bound D σ (flatBorelFamily P f ν) (fun i => l i + (ν i).re))
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) (x : E) :
    letI := D.adelicTopology
    borelWhittakerCoefficient U₀ ψ (kpEisensteinSeries D σ (flatBorelFamily P f₀ ν)) x =
      ∑' q : Q, kpJacquetIntegral U₀ m ψ (fun g => flatBorelFamily P f ν (g * x))
        (σ (diag (Quotient.out q))) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := numberField_countable K
  have : Countable Kˣ := Function.Injective.countable fun _ _ h => Units.ext h
  have : Countable (Q) := (QuotientGroup.mk_surjective (s := kpRationalPowerCenterTorus D 0 σ)).countable
  have hFc : Continuous fun g => flatBorelFamily P f ν (g * x) := hF.comp (continuous_id.mul continuous_const)
  obtain ⟨_, heq⟩ := integral_tsum_kpJacquetIntegrand D hOpen hπ hA σ hσ m hm hν ψ hψ hFc
    (fun q : Q => σ (diag (Quotient.out q))) (bound_translate D σ hb x)
  rw [unfold_at D hOpen hπ hA σ hσ m hm hω hl hf₀ hν ψ hψ hψK hψ1 x, ← heq]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp only [kpJacquetIntegrand]
  rw [flatBorelFamily_eq_tsum_rational_borel_mul hσ _
    (fun _ => diagonalMatrixUnits_mem_singletons_parabolic _) (hsum _) ν, ← tsum_mul_right]
  simp only [one_mul, mul_assoc]

end Langlands.KazhdanPatterson.RankTwoProduct
