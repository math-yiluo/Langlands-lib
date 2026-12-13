import Langlands.Covering.KazhdanPatterson.KPScaledArchimedeanIntegral
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerGlobalCrossRatio

/-! # The Jacquet comparison at finite and infinite evaluation points -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic

universe u v w

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

open NormalizedTwoCocycle.Extension (inl)
open PrimitiveAdelicHeight Langlands.Global.AdelicCoordinateExhaustion
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

section Unfold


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

theorem kpTranslatedWhittakerUnfolding [Finite A]
    [CompactSpace (AdeleQuotient K)]
    (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1) (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (F ν)) g =
      kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (fun x => F ν (x * g)) 1 := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := D.adelic_isTopologicalGroup hOpen
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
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
  refine (borelWhittakerCoefficient_genuineEisensteinSeries U L.val _ hFc μ hμ hcompat hlc hlrat
    hFB habs hn hcent hpow L.property hFu ψ hψ hψK hψ1 g).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp only [kpJacquetIntegrand, borelIntertwiningIntegrand, one_mul]
  rfl

end Unfold

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "p" => kpNumberFieldAdelicProjection D
local notation "S∞" => kpArchimedeanPlaces K

local notation "Place" => NumberField.InfinitePlace K

section Factors

variable {D} (j : KPComplexPlaceLiftFamily D) (xb y : D.RestrictedLocalCovers)

def kpTranslatedFinitePart (Z : W → Adeles K) : kpFiniteAdelicCover D :=
  ⟨D.coverMap (D.restrictIn S∞ᶜ (xb * kpWeylUnipotentFamily D hA Z * y)) *
      inl D.cocycle (∏ v, kpComplexDefect D j (xb * y) v),
    mul_mem (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D _)
      (inl_mem_kpFiniteAdelicCover D _)⟩

def kpTranslatedFiniteFactor (G : kpFiniteAdelicCover D → ℂ) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle) (Z : W → Adeles K) : ℂ :=
  G (kpTranslatedFinitePart hA j xb y Z) *
    borelIwasawaHeightCharacter ν
      (p (D.coverMap (D.restrictIn S∞ᶜ (xb * kpWeylUnipotentFamily D hA Z * y)))) *
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) : Circle) : ℂ)

end Factors

variable {D}

omit [IsTotallyComplex K] in
theorem kpFiniteAdelicCover_eval (y : D.RestrictedLocalCovers)
    (hy : D.coverMap y ∈ kpFiniteAdelicCover D) (v : Place) : (y (.inr v)).right = 1 := by
  rw [← kpAdelicGLEval_projection_coverMap, kpAdelicGLEval_inr_eq_archimedeanCompletionComponent,
    ArchimedeanPlaceModel.completionComponent, MonoidHom.comp_apply]
  rw [show (AdelicGL.infinite K r).toMonoidHom (p (D.coverMap y)) = 1 from hy, map_one]
  rfl

set_option maxHeartbeats 800000 in
theorem kpJacquetIntegrand_translated_eq_mul
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {f : D.cocycle.Extension → ℂ} {G : kpFiniteAdelicCover D → ℂ}
    {F : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ}
    (hf : IsKPComplexSectionFactorization D j f G F) (ν : Fin r → ℂ)
    {y : D.RestrictedLocalCovers} (hy : D.coverMap y ∈ kpFiniteAdelicCover D)
    (t : Place → GeneralLinear r ℂ)
    (ψ : AddChar (Adeles K) Circle) (Y : W → Adeles K) :
    letI := D.adelicTopology
    kpJacquetIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (fun x => flatBorelFamily p f ν (x * (D.coverMap y * kpAdelicComplexLift D j t))) 1 Y =
      kpTranslatedArchFactor j xb t F ν ψ (kpPlaceSetIdempotent S∞ • Y) *
        kpTranslatedFiniteFactor hA j xb y G ν ψ (Y - kpPlaceSetIdempotent S∞ • Y) := by
  let := D.adelicTopology
  have hSinf : ∀ w : NumberField.InfinitePlace K, (Sum.inr w : V) ∈ S∞ :=
    inr_mem_kpArchimedeanPlaces
  rw [kpJacquetIntegrand, one_mul, ← hxb,
    borelUnipotentLift_eq_coverMap_kpUnipotentLocalFamily D hA hOpen hπ σ hσ,
    ← coverMap_kpComplexLiftFamily_apply, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
  set z := xb * kpWeylUnipotentFamily D hA Y * y * kpComplexLiftFamily D j t with hz_def
  have hY : ∀ v, kpWeylUnipotentFamily D hA Y (.inr v) = j v (kpComplexWeylUnipotent Y v) :=
    kpWeylUnipotentFamily_inr hA hsec Y
  have hy₀ (v : Place) : kpComplexCoordinates D y v = 1 := by
    change kpComplexPlaceLinearEquiv _ r (y (.inr v)).right = 1
    rw [kpFiniteAdelicCover_eval y hy, map_one]
  have hτ : kpComplexCoordinates D z =
      fun v => kpComplexCoordinates D xb v *
        kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v * t v := by
    funext v
    rw [hz_def, kpComplexCoordinates_mul, kpComplexCoordinates_mul, kpComplexCoordinates_mul,
      kpComplexCoordinates_of_eq hsec hY, hy₀, mul_one, kpComplexWeylUnipotent_smul,
      kpComplexCoordinates_of_eq hsec (kpComplexLiftFamily_inr D j t)]
  have hd : ∀ v, kpComplexDefect D j z v = kpComplexDefect D j (xb * y) v := by
    intro v
    have hc : Commute (kpWeylUnipotentFamily D hA Y (.inr v)) (y (.inr v)) := by
      have he : y (.inr v) = inl (D.localCocycle (.inr v)) (y (.inr v)).left :=
        NormalizedTwoCocycle.Extension.ext rfl (kpFiniteAdelicCover_eval y hy v)
      rw [he]
      exact Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ _) _
    rw [hz_def, kpComplexDefect_mul_of_eq hsec _ (kpComplexLiftFamily_inr D j t),
      ← kpComplexDefect_mul_of_eq hsec (xb * y) hY v]
    have he : (xb * kpWeylUnipotentFamily D hA Y * y) (.inr v) =
        (xb * y * kpWeylUnipotentFamily D hA Y) (.inr v) := by
      change xb (.inr v) * kpWeylUnipotentFamily D hA Y (.inr v) * y (.inr v) =
        xb (.inr v) * y (.inr v) * kpWeylUnipotentFamily D hA Y (.inr v)
      rw [mul_assoc, hc.eq, mul_assoc]
    unfold kpComplexDefect kpComplexCoordinates
    rw [he]
  have ht : D.restrictIn S∞ᶜ (kpComplexLiftFamily D j t) = 1 := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _
        (Set.mem_compl (inl_notMem_kpArchimedeanPlaces v)), kpComplexLiftFamily_inl]
      rfl
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _
        (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))]
      rfl
  have hres : D.restrictIn S∞ᶜ z =
      D.restrictIn S∞ᶜ (xb * kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent S∞ • Y) * y) := by
    rw [hz_def, map_mul, ht, mul_one, map_mul, map_mul, map_mul, map_mul,
      ← restrictIn_compl_kpWeylUnipotentFamily, RestrictedProductCocycleData.restrictIn_restrictIn]
  have hcomm := D.commute_coverMap_restrictIn_restrictIn_compl S∞ z z
  rw [coverMap_restrictIn_kpArchimedeanPlaces hsec z] at hcomm
  have hzsplit : D.coverMap z =
      (D.coverMap (D.restrictIn S∞ᶜ z) * inl D.cocycle (∏ v, kpComplexDefect D j z v)) *
        kpAdelicComplexLift D j (kpComplexCoordinates D z) := by
    rw [← D.coverMap_restrictIn_mul_restrictIn_compl S∞ z,
      coverMap_restrictIn_kpArchimedeanPlaces hsec z, hcomm.eq, mul_assoc]
  have hG : (⟨D.coverMap (D.restrictIn S∞ᶜ z) * inl D.cocycle (∏ v, kpComplexDefect D j z v),
      mul_mem (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D _)
        (inl_mem_kpFiniteAdelicCover D _)⟩ : kpFiniteAdelicCover D) =
      kpTranslatedFinitePart hA j xb y (Y - kpPlaceSetIdempotent S∞ • Y) := by
    apply Subtype.ext
    change D.coverMap (D.restrictIn S∞ᶜ z) * inl D.cocycle (∏ v, kpComplexDefect D j z v) =
      D.coverMap (D.restrictIn S∞ᶜ
        (xb * kpWeylUnipotentFamily D hA (Y - kpPlaceSetIdempotent S∞ • Y) * y)) *
      inl D.cocycle (∏ v, kpComplexDefect D j (xb * y) v)
    rw [hres, Finset.prod_congr rfl fun v _ => hd v]
  have hfz : f (D.coverMap z) =
      G (kpTranslatedFinitePart hA j xb y (Y - kpPlaceSetIdempotent S∞ • Y)) *
        ∏ v, F v (kpComplexCoordinates D z v) := by
    rw [hzsplit, ← hG]
    exact hf ⟨_, mul_mem (coverMap_restrictIn_compl_mem_kpFiniteAdelicCover D _)
      (inl_mem_kpFiniteAdelicCover D _)⟩ (kpComplexCoordinates D z)
  have hharch : borelIwasawaHeightCharacter ν (p (D.coverMap (D.restrictIn S∞ z))) =
      borelIwasawaHeightCharacter ν (p (kpAdelicComplexLift D j (kpComplexCoordinates D z))) := by
    rw [coverMap_restrictIn_kpArchimedeanPlaces hsec z, map_mul, kpNumberFieldAdelicProjection_inl,
      one_mul]
  have hψ : ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) =
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (kpPlaceSetIdempotent S∞ • Y))) : Circle) : ℂ) *
      ((ψ (-simpleRootEntrySum
        (weylInversionMatrix Fin.revPerm (Y - kpPlaceSetIdempotent S∞ • Y))) : Circle) : ℂ) := by
    conv_lhs => rw [← add_sub_cancel (kpPlaceSetIdempotent S∞ • Y) Y]
    rw [weylInversionMatrix_add, simpleRootEntrySum_add, neg_add, AddChar.map_add_eq_mul,
      Circle.coe_mul]
  change flatBorelFamily p f ν (D.coverMap z) * ((ψ (-simpleRootEntrySum
    (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ) = _
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter,
    borelIwasawaHeightCharacter_projection_coverMap_eq_mul D hSinf ν z, hharch, hfz, hψ, hres,
    kpTranslatedArchFactor, kpTranslatedFiniteFactor, hτ]
  ring

theorem kpTranslatedJacquetIntegral_swap
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : letI : MeasurableSpace (Adeles K) := borel (Adeles K); μ.IsAddHaarMeasure)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {f f' : D.cocycle.Extension → ℂ} {G : kpFiniteAdelicCover D → ℂ}
    {F F' : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ}
    (hf : IsKPComplexSectionFactorization D j f G F)
    (hf' : IsKPComplexSectionFactorization D j f' G F') (ν : Fin r → ℂ)
    {y : D.RestrictedLocalCovers} (hy : D.coverMap y ∈ kpFiniteAdelicCover D)
    (t t' : Place → GeneralLinear r ℂ)
    (ψ : AddChar (Adeles K) Circle) (c : (W → Adeles K) → ℂ) :
    letI := D.adelicTopology
    kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (fun x => flatBorelFamily p f ν (x * (D.coverMap y * kpAdelicComplexLift D j t))) 1 *
      kpPlaceSetSplitIntegral μ S∞ (kpTranslatedArchFactor j xb t' F' ν ψ) c =
    kpPlaceSetSplitIntegral μ S∞ (kpTranslatedArchFactor j xb t F ν ψ) c *
      kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
        (fun x => flatBorelFamily p f' ν (x * (D.coverMap y * kpAdelicComplexLift D j t'))) 1 := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ
  let P : (W → Adeles K) →+ (W → Adeles K) :=
    { toFun := fun Y => kpPlaceSetIdempotent S∞ • Y
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  have hP : Continuous P := continuous_const_smul _
  have hPP : ∀ Y, P (P Y) = P Y := fun Y => by
    change kpPlaceSetIdempotent S∞ • kpPlaceSetIdempotent S∞ • Y = kpPlaceSetIdempotent S∞ • Y
    rw [smul_smul, kpPlaceSetIdempotent_mul_self]
  have hJ : ∀ (t₀ : Place → GeneralLinear r ℂ) {f₀ : D.cocycle.Extension → ℂ}
      {F₀ : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ},
      IsKPComplexSectionFactorization D j f₀ G F₀ →
      kpJacquetIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
          (fun x => flatBorelFamily p f₀ ν (x * (D.coverMap y * kpAdelicComplexLift D j t₀))) 1 =
        ∫ Y, kpTranslatedArchFactor j xb t₀ F₀ ν ψ (P Y) *
          kpTranslatedFiniteFactor hA j xb y G ν ψ (Y - P Y) ∂(Measure.pi fun _ => μ) := by
    intro t₀ f₀ F₀ hf₀
    rw [kpJacquetIntegral]
    congr 1
    funext Y
    exact kpJacquetIntegrand_translated_eq_mul hA hOpen hπ σ hσ hsec hxb hf₀ ν hy t₀ ψ Y
  rw [hJ t hf, hJ t' hf', kpPlaceSetSplitIntegral, kpPlaceSetSplitIntegral]
  exact Langlands.Covering.integral_projection_mul_integral_projection_swap
    (Measure.pi fun _ => μ) P hP hPP _ _ _ _

set_option maxHeartbeats 800000 in
/-- The two sections share the finite factor. Both coefficients are evaluated at the same
finite element, with arbitrary and possibly different complex evaluation points. -/
theorem kpTranslatedWhittakerCrossRatio [Finite A]
    [CompactSpace (AdeleQuotient K)] (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in Filter.cofinite,
      IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    {f f' : D.cocycle.Extension → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (hf' : f' ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {G : kpFiniteAdelicCover D → ℂ} {k k' : Place → Fin r → ℤ}
    {Fl Fl' : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hFl : ∀ v, IsKPComplexFlatFamily (k v) (Fl v))
    (hFl' : ∀ v, IsKPComplexFlatFamily (k' v) (Fl' v)) (s : Place → Fin r → ℂ)
    (hfac : IsKPComplexSectionFactorization D j f G fun v => Fl v (s v))
    (hfac' : IsKPComplexSectionFactorization D j f' G fun v => Fl' v (s v))
    {F F' : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    (hF' : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f' F')
    {ν : Fin r → ℂ} (hν : ν ∈ kpEisensteinConvergenceSet l)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ1 : ∃ a, ψ a ≠ 1)
    {b : Place → ℂˣ} (hψC : IsKPComplexWhittakerScale ψ b)
    (g : kpFiniteAdelicCover D) (t t' : Place → GeneralLinear r ℂ) :
    letI := D.adelicTopology
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (F ν)) (g.val * kpAdelicComplexLift D j t) *
      ∏ v, kpScaledIntegral (b v) (t' v) (Fl' v (s v + ν)) =
    borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (kpEisensteinSeries D σ (F' ν)) (g.val * kpAdelicComplexLift D j t') *
      ∏ v, kpScaledIntegral (b v) (t v) (Fl v (s v + ν)) := by
  let := D.adelicTopology
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar (K := K)
  obtain ⟨xb, hxb⟩ :=
    D.coverMap_surjective (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹
  obtain ⟨y, hy⟩ := D.coverMap_surjective g.val
  have hym : D.coverMap y ∈ kpFiniteAdelicCover D := hy.symm ▸ g.property
  have hW := (kpTranslatedWhittakerUnfolding D c hOpen hπ hA σ hσ
    μ hμ hω hl hf hF hν ψ hψ hψK hψ1 (g.val * kpAdelicComplexLift D j t))
  have hW' := (kpTranslatedWhittakerUnfolding D c hOpen hπ hA σ hσ
    μ hμ hω hl hf' hF' hν ψ hψ hψK hψ1 (g.val * kpAdelicComplexLift D j t'))
  have hx := kpTranslatedJacquetIntegral_swap hOpen hπ hA σ hσ μ hμ.1 hsec hxb
    hfac hfac' ν hym t t' ψ
    (Set.indicator (integralOutside _ (∅ : Finset (Langlands.Global.FinitePlace K))) 1)
  rw [kpPlaceSetSplitIntegral_kpTranslatedArchFactor μ hμ hsec σ hσ hxb hFl' s ν ψ hψC t',
    kpPlaceSetSplitIntegral_kpTranslatedArchFactor μ hμ hsec σ hσ hxb hFl s ν ψ hψC t, hy] at hx
  obtain rfl := hF.eq_flatBorelFamily
  obtain rfl := hF'.eq_flatBorelFamily
  have hC : ((((kpSelectedPlaceCovolume K)⁻¹ ^
      Fintype.card (permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) : ℝ)) : ℂ) ≠ 0 :=
    by exact_mod_cast (pow_pos (inv_pos.mpr kpSelectedPlaceCovolume_pos) _).ne'
  rw [hW, hW']
  apply mul_left_cancel₀ hC
  linear_combination hx

end Langlands.KazhdanPatterson
