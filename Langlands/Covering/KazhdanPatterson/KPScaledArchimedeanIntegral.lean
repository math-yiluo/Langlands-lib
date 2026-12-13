import Langlands.Covering.KazhdanPatterson.KPComplexArchimedeanSplitIntegral
import Langlands.Covering.KazhdanPatterson.KPComplexKFiniteJacquetNonzero
import Langlands.Global.Factors.HeckeLocalData
import Langlands.LocalFactor.ArchimedeanCharacterExistence

/-! # The translated complex Jacquet integral for general additive characters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory ComplexConjugate
open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Global.AdelicCoordinateExhaustion
open Langlands.LocalFactor.Archimedean (complexStandardMeasure complexStandardCharacter)
open PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u w


open Langlands.HarmonicAnalysis (UnitaryAdditiveCharacter)
open Langlands.LocalFactor.Archimedean (complexScaledCharacter exists_complexScaledCharacter)
open Langlands.Global.RankinSelbergGlobal
open ComplexCompactProfileFamily (characterList compactRestriction compactRestriction_isCompactProfile
  standardSection_compactRestriction)
open ComplexGodementJacquetComparison (openCellIntegral)
open ComplexJacquetUnipotentMeasure (entryHaar)
open ComplexJacquetContinuation
open Langlands.Archimedean

section Local

variable {r : ℕ}

attribute [local instance] ArchimedeanLocal.archimedeanComplexNMeasurable
  ArchimedeanLocal.archimedeanComplexNBorel

/-- The scale includes the sign of the Whittaker phase. -/
def kpScaledIntegrand (b : ℂˣ) (t : GeneralLinear r ℂ) (f : GeneralLinear r ℂ → ℂ)
    (x : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)) → ℂ) : ℂ :=
  (complexScaledCharacter b).complex
    (∑ p : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
      if (p.1.2 : ℕ) = p.1.1 + 1 then x p else 0) *
    f ((GeneralLinear.permutation r ℂ Fin.revPerm)⁻¹ *
      ((inversionCoordinates (F := ℂ) Fin.revPerm).symm x).val * t)

def kpScaledIntegral (b : ℂˣ) (t : GeneralLinear r ℂ) (f : GeneralLinear r ℂ → ℂ) : ℂ :=
  ∫ x, kpScaledIntegrand b t f x
    ∂kpComplexCoordinateMeasure (InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)))

theorem kpScaledIntegral_eq (b : ℂˣ) (t : GeneralLinear (r + 1) ℂ)
    (f : GeneralLinear (r + 1) ℂ → ℂ) :
    kpScaledIntegral b t f = openCellIntegral b (entryHaar complexStandardMeasure (r + 1)) f t := by
  have hw : (GeneralLinear.permutation (r + 1) ℂ Fin.revPerm)⁻¹ = weylLong (r + 1) ℂ := by
    rw [← GeneralLinear.weylLong_inv]
    rfl
  unfold openCellIntegral kpScaledIntegral
  rw [← (measurePreserving_revUnipotent (r + 1)).integral_comp
    (measurableEmbedding_revUnipotent (r + 1))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [kpScaledIntegrand, hw, sum_adjacent_revUnipotent, mul_comm]
  rfl

theorem exists_kpScaledIntegral_continuation (b : ℂˣ) (t : GeneralLinear (r + 1) ℂ)
    {k : Fin (r + 1) → ℤ} {F : (Fin (r + 1) → ℂ) → GeneralLinear (r + 1) ℂ → ℂ}
    (hF : IsKPComplexKFiniteFlatFamily k F) :
    ∃ C : (Fin (r + 1) → ℂ) → ℂ, Differentiable ℂ C ∧
      ∀ s ∈ kpComplexDominantRegion (r + 1), C s = kpScaledIntegral b t (F s) := by
  have hm (s : Fin (r + 1) → ℂ) :
      F s ∈ Automorphic.complexStandardKFinite (r + 1) (characterList k s) := by
    rw [← kFiniteFunctions_kpComplexCharacterFamily]
    exact hF.2 s
  have hC := canonicalJacquetFamily_properties complexStandardMeasure b k (compactRestriction (F 0))
    (compactRestriction_isCompactProfile (hm 0))
  refine ⟨_, hC.2.1 t, fun s hs => ?_⟩
  have he : compactRestriction (F 0) = compactRestriction (F s) := by
    funext g
    exact hF.1.2 0 s _ g.property
  rw [kpScaledIntegral_eq, hC.2.2.2 s ((mem_kpComplexDominantRegion_iff_chamber s).mp hs) t,
    he, standardSection_compactRestriction (hm s)]

theorem continuous_kpScaledIntegrand (b : ℂˣ) (t : GeneralLinear r ℂ)
    {f : GeneralLinear r ℂ → ℂ} (hf : Continuous f) : Continuous (kpScaledIntegrand b t f) := by
  unfold kpScaledIntegrand
  refine Continuous.mul ((complexScaledCharacter b).continuous_complex.comp
    (continuous_finsetSum _ fun p _ => ?_)) (hf.comp ((continuous_const.mul
      (continuous_subtype_val.comp (inversionCoordinates (F := ℂ) Fin.revPerm).symm.continuous)).mul
      continuous_const))
  by_cases h : (p.1.2 : ℕ) = p.1.1 + 1
  · simp only [h, ite_true]
    exact continuous_apply p
  · simp only [h, ite_false]
    exact continuous_const

theorem measurable_kpScaledIntegrand_comp (b : ℂˣ) (t : GeneralLinear r ℂ)
    {f : GeneralLinear r ℂ → ℂ} (hf : Continuous f) :
    Measurable fun z : ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) → ℂ =>
      kpScaledIntegrand b t f (fun q => z (kpRevInversionRootEquiv r q)) :=
  ((continuous_kpScaledIntegrand b t hf).comp
    (continuous_pi fun q => continuous_apply (kpRevInversionRootEquiv r q))).measurable

/-- The local Jacquet integral in the coordinates indexed by `permutationInversions r w₀⁻¹`. -/
theorem integral_kpScaledIntegrand_comp (b : ℂˣ) (t : GeneralLinear r ℂ)
    (f : GeneralLinear r ℂ → ℂ) :
    ∫ z : ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) → ℂ,
        kpScaledIntegrand b t f (fun q => z (kpRevInversionRootEquiv r q))
          ∂(Measure.pi fun _ => complexStandardMeasure.measure) =
      kpScaledIntegral b t f := by
  have : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  have he := measurePreserving_piCongrLeft
    (fun _ : ↥(permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹) =>
      complexStandardMeasure.measure) (kpRevInversionRootEquiv r)
  refine (he.integral_comp' _).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  change kpScaledIntegrand b t f
    (fun q => (Equiv.piCongrLeft (fun _ => ℂ) (kpRevInversionRootEquiv r) x)
      (kpRevInversionRootEquiv r q)) = kpScaledIntegrand b t f x
  simp only [Equiv.piCongrLeft_apply_apply]

end Local

section Character

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {r : ℕ}

local notation "S∞" => kpArchimedeanPlaces K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹

open HeckeFunctionalEquation

/-- Agreement at the infinite places, with the negative sign already absorbed. -/
def IsKPComplexWhittakerScale (ψ : AddChar (Adeles K) Circle)
    (b : NumberField.InfinitePlace K → ℂˣ) : Prop :=
  ∀ (v : NumberField.InfinitePlace K) (x : InfiniteCompletion K v),
    ψ (-infiniteAdditiveInclusion K v x) =
      complexScaledCharacter (b v) (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex v) x)

theorem exists_kpComplexWhittakerScale (ψ : AddChar (Adeles K) Circle) (hc : Continuous ψ)
    (hK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hne : ψ ≠ 1) :
    ∃ b, IsKPComplexWhittakerScale ψ b := by
  unfold IsKPComplexWhittakerScale
  apply Classical.axiomOfChoice (r := fun (v : NumberField.InfinitePlace K) (z : ℂˣ) =>
    ∀ x : InfiniteCompletion K v, ψ (-infiniteAdditiveInclusion K v x) =
      complexScaledCharacter z (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (IsTotallyComplex.isComplex v) x))
  intro p
  let ψ₀ : UnitaryAdditiveCharacter (Adeles K) := ⟨ψ, hc, hne⟩
  let χ := globalInfiniteAdditiveComponent ψ₀ hK p
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)
  let t : ℂ →+ p.Completion := -e.symm.toAddMonoidHom
  have ht : Continuous t :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (IsTotallyComplex.isComplex p)).symm.continuous.neg
  have hn : χ.toAddChar.compAddMonoidHom t ≠ 1 := by
    intro h
    apply χ.nontrivial
    apply DFunLike.ext
    intro x
    have he : t (e (-x)) = x := by
      change -e.symm (e (-x)) = x
      rw [RingEquiv.symm_apply_apply, neg_neg]
    rw [← he]
    exact DFunLike.congr_fun h (e (-x))
  obtain ⟨b, hb⟩ := exists_complexScaledCharacter
    ⟨χ.toAddChar.compAddMonoidHom t, χ.continuous_toFun.comp ht, hn⟩
  refine ⟨b, fun x => ?_⟩
  have he := hb (e x)
  change ψ (infiniteAdditiveInclusion K p (-e.symm (e x))) = _ at he
  rw [RingEquiv.symm_apply_apply, map_neg] at he
  exact he

theorem kpScaledCharacter_eq_prod (ψ : AddChar (Adeles K) Circle)
    {b : NumberField.InfinitePlace K → ℂˣ} (hψ : IsKPComplexWhittakerScale ψ b)
    (Y : W → Adeles K) :
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm
        (kpPlaceSetIdempotent S∞ • Y))) : Circle) : ℂ) =
      ∏ v, ((complexScaledCharacter (b v)
        (∑ q : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
          if (q.1.2 : ℕ) = q.1.1 + 1 then kpComplexInversionCoordinates Y v q else 0) :
            Circle) : ℂ) := by
  classical
  have hsum : simpleRootEntrySum (weylInversionMatrix Fin.revPerm
      (kpPlaceSetIdempotent S∞ • Y)) =
      ∑ v, HeckeFunctionalEquation.infiniteAdditiveInclusion K v
        (∑ q : InversionRoot (Fin.revPerm : Equiv.Perm (Fin r)),
          if (q.1.2 : ℕ) = q.1.1 + 1 then (Y (kpRevInversionRootEquiv r q)).1 v else 0) := by
    rw [simpleRootEntrySum_weylInversionMatrix_eq_sum_inversionRoot]
    simp_rw [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [Pi.smul_apply, smul_eq_mul, kpPlaceSetIdempotent_archimedean_mul]
    · simp
  have hprod : ∀ f : NumberField.InfinitePlace K → Circle,
      ((∏ v, f v : Circle) : ℂ) = ∏ v, (f v : ℂ) := fun f => map_prod Circle.coeHom f _
  rw [hsum, ← Finset.sum_neg_distrib, addChar_map_finset_sum, hprod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hψ, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

end Character

section Pointwise

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "S∞" => kpArchimedeanPlaces K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "Place" => NumberField.InfinitePlace K

def kpTranslatedArchFactor (j : KPComplexPlaceLiftFamily D) (xb : D.RestrictedLocalCovers)
    (t : Place → GeneralLinear r ℂ)
    (F : NumberField.InfinitePlace K → GeneralLinear r ℂ → ℂ)
    (ν : Fin r → ℂ) (ψ : AddChar (Adeles K) Circle) (Z : W → Adeles K) : ℂ :=
  (∏ v, F v (kpComplexCoordinates D xb v * kpComplexWeylUnipotent Z v * t v)) *
    borelIwasawaHeightCharacter ν
      (kpNumberFieldAdelicProjection D (kpAdelicComplexLift D j fun v => kpComplexCoordinates D xb v * kpComplexWeylUnipotent Z v * t v)) *
    ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Z)) : Circle) : ℂ)

theorem kpTranslatedArchFactor_smul_eq_prod {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {k : Place → Fin r → ℤ} {Fl : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hF : ∀ v, IsKPComplexFlatFamily (k v) (Fl v)) (s : Place → Fin r → ℂ) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle)
    {b : Place → ℂˣ} (hψ : IsKPComplexWhittakerScale ψ b) (t : Place → GeneralLinear r ℂ)
    (Y : W → Adeles K) :
    kpTranslatedArchFactor j xb t (fun v => Fl v (s v)) ν ψ (kpPlaceSetIdempotent S∞ • Y) =
      ∏ v, kpScaledIntegrand (b v) (t v) (Fl v (s v + ν))
        (kpComplexInversionCoordinates Y v) := by
  set x : Place → GeneralLinear r ℂ := fun v => (permutation r ℂ Fin.revPerm)⁻¹ *
    ((inversionCoordinates (F := ℂ) Fin.revPerm).symm (kpComplexInversionCoordinates Y v)).val * t v
    with hx
  have h1 : ∀ v, kpComplexCoordinates D xb v *
      kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v * t v = x v := fun v => by
    rw [kpComplexWeylUnipotent_smul, kpComplexCoordinates_eq_permutation_inv σ hσ hxb,
      kpComplexWeylUnipotent_eq_inversionCoordinates]
  have h1' : (fun v => kpComplexCoordinates D xb v *
      kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v * t v) = x := funext h1
  have hprod : ∏ v, Fl v (s v) (kpComplexCoordinates D xb v *
      kpComplexWeylUnipotent (kpPlaceSetIdempotent S∞ • Y) v * t v) = ∏ v, Fl v (s v) (x v) :=
    Finset.prod_congr rfl fun v _ => by rw [h1 v]
  rw [kpTranslatedArchFactor, hprod, h1', kpScaledCharacter_eq_prod ψ hψ Y,
    mul_comm (∏ v, Fl v (s v) (x v)), borelIwasawaHeightCharacter_mul_prod_flat hsec hF s ν x,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [kpScaledIntegrand, mul_comm]
  rfl

end Pointwise

section Integral

open Langlands.Global.RankinSelbergGlobal.RectangleTate

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable
  completionLocallyCompact

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}

local notation "S∞" => kpArchimedeanPlaces K
local notation "W" => permutationInversions r (Fin.revPerm : Equiv.Perm (Fin r))⁻¹
local notation "Place" => NumberField.InfinitePlace K

local notation "S₀" => (∅ : Finset (Langlands.Global.FinitePlace K))

open scoped Classical in
theorem kpPlaceSetSplitIntegral_kpTranslatedArchFactor
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    {j : KPComplexPlaceLiftFamily D}
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    {xb : D.RestrictedLocalCovers}
    (hxb : D.coverMap xb = (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹)
    {k : Place → Fin r → ℤ} {Fl : Place → (Fin r → ℂ) → GeneralLinear r ℂ → ℂ}
    (hF : ∀ v, IsKPComplexFlatFamily (k v) (Fl v)) (s : Place → Fin r → ℂ) (ν : Fin r → ℂ)
    (ψ : AddChar (Adeles K) Circle)
    {b : Place → ℂˣ} (hψ : IsKPComplexWhittakerScale ψ b) (t : Place → GeneralLinear r ℂ) :
    kpPlaceSetSplitIntegral μ S∞ (kpTranslatedArchFactor j xb t (fun v => Fl v (s v)) ν ψ)
        (Set.indicator (integralOutside W S₀) 1) =
      ((kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card W : ℝ) *
        ∏ v, kpScaledIntegral (b v) (t v) (Fl v (s v + ν)) := by
  classical
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  -- the local integrand at the complex place `w`, in the coordinates indexed by `W`
  have hgm : ∀ w : {w : NumberField.InfinitePlace K // w.IsComplex}, Measurable fun z : W → ℂ =>
      kpScaledIntegrand (b w.1) (t w.1) (Fl w.1 (s w.1 + ν))
        (fun q => z (kpRevInversionRootEquiv r q)) := fun w =>
    measurable_kpScaledIntegrand_comp (b w.1) (t w.1)
      (continuous_of_mem_principalSeries_complex ((hF w.1).1 (s w.1 + ν)))
  have hG : Measurable fun p : W → mixedEmbedding.mixedSpace K × (∀ w : S₀, FiniteCompletion K w.1) =>
      ∏ w : {w : NumberField.InfinitePlace K // w.IsComplex}, kpScaledIntegrand (b w.1) (t w.1) (Fl w.1 (s w.1 + ν))
        (fun q => (p (kpRevInversionRootEquiv r q)).1.2 w) := by
    refine Finset.measurable_prod
      (f := fun (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (p : W → mixedEmbedding.mixedSpace K × (∀ w : S₀, FiniteCompletion K w.1)) =>
        kpScaledIntegrand (b w.1) (t w.1) (Fl w.1 (s w.1 + ν))
          (fun q => (p (kpRevInversionRootEquiv r q)).1.2 w)) Finset.univ fun w _ => ?_
    have hcoord : Measurable fun x : mixedEmbedding.mixedSpace K => x.2 w :=
      ((continuous_apply w).comp continuous_snd).measurable
    have h1 : ∀ i : W, Measurable fun p : W → mixedEmbedding.mixedSpace K ×
        (∀ w : S₀, FiniteCompletion K w.1) => (p i).1 :=
      fun i => measurable_fst.comp (measurable_pi_apply i)
    have h2 : Measurable fun p : W → mixedEmbedding.mixedSpace K ×
        (∀ w : S₀, FiniteCompletion K w.1) => fun i => (p i).1.2 w :=
      Measurable.of_eval fun i => hcoord.comp (h1 i)
    have h3 := (hgm w).comp h2
    exact h3
  have hint : ∀ Y : W → Adeles K,
      kpTranslatedArchFactor j xb t (fun v => Fl v (s v)) ν ψ (kpPlaceSetIdempotent S∞ • Y) *
        Set.indicator (integralOutside W S₀) 1 (Y - kpPlaceSetIdempotent S∞ • Y) =
      Set.indicator (integralOutside W S₀)
        (fun Y => ∏ w : {w : NumberField.InfinitePlace K // w.IsComplex}, kpScaledIntegrand (b w.1) (t w.1) (Fl w.1 (s w.1 + ν))
          (fun q => (kpSelectedPlaceCoordinates S₀ (Y (kpRevInversionRootEquiv r q))).1.2 w)) Y := by
    intro Y
    rw [kpTranslatedArchFactor_smul_eq_prod hsec σ hσ hxb hF s ν ψ hψ t Y]
    by_cases hY : Y ∈ integralOutside W S₀
    · rw [Set.indicator_of_mem ((sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff Y).2 hY),
        Set.indicator_of_mem hY, Pi.one_apply, mul_one]
      exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v => IsTotallyComplex.isComplex v)
        _ _ fun w => rfl).symm
    · rw [Set.indicator_of_notMem
        (mt (sub_kpPlaceSetIdempotent_smul_mem_integralOutside_iff Y).1 hY),
        Set.indicator_of_notMem hY, mul_zero]
  have hsplit : kpPlaceSetSplitIntegral μ S∞
      (kpTranslatedArchFactor j xb t (fun v => Fl v (s v)) ν ψ)
        (Set.indicator (integralOutside W S₀) 1) =
      ∫ Y in integralOutside W S₀, (fun p : W → mixedEmbedding.mixedSpace K ×
          (∀ w : S₀, FiniteCompletion K w.1) =>
        ∏ w : {w : NumberField.InfinitePlace K // w.IsComplex}, kpScaledIntegrand (b w.1) (t w.1) (Fl w.1 (s w.1 + ν))
          (fun q => (p (kpRevInversionRootEquiv r q)).1.2 w))
          (fun i => kpSelectedPlaceCoordinates S₀ (Y i)) ∂(Measure.pi fun _ => μ) := by
    unfold kpPlaceSetSplitIntegral
    simp_rw [hint]
    exact integral_indicator (measurableSet_integralOutside S₀)
  -- the selected-place measure with no finite places
  let ν₀ : ∀ w : S₀, Measure (FiniteCompletion K w.1) := fun w => (Finset.notMem_empty _ w.2).elim
  have : ∀ w : S₀, (ν₀ w).IsAddHaarMeasure := fun w => (Finset.notMem_empty _ w.2).elim
  have : ∀ w : S₀, SigmaFinite (ν₀ w) := fun w => (Finset.notMem_empty _ w.2).elim
  have hν₀ : ∀ w : S₀, ν₀ w (w.1.adicCompletionIntegers K) = 1 :=
    fun w => (Finset.notMem_empty _ w.2).elim
  rw [hsplit, kpSetIntegralSelectedPlaceProductHaar hμ ν₀ hν₀ hG]
  have : SigmaFinite (kpSelectedPlaceMeasure ν₀) := by
    unfold kpSelectedPlaceMeasure
    infer_instance
  have hφ := measurePreserving_kpSelectedPlaceMeasure_empty ν₀
    (fun w => ((NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
      (IsTotallyComplex.isComplex w.1)) w.2).elim)
    (fun w => (Finset.notMem_empty _ w.2).elim)
  have hΦ := measurePreserving_pi (fun _ : W => Measure.pi fun _ : {w : NumberField.InfinitePlace K // w.IsComplex} => complexStandardMeasure.measure)
    (fun _ : W => kpSelectedPlaceMeasure ν₀) (fun _ => hφ)
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable hG.aestronglyMeasurable,
    integral_pi_pi_prod_column complexStandardMeasure.measure
      (fun (w : {w : NumberField.InfinitePlace K // w.IsComplex}) (z : W → ℂ) => kpScaledIntegrand (b w.1) (t w.1) (Fl w.1 (s w.1 + ν))
        (fun q => z (kpRevInversionRootEquiv r q))),
    Finset.prod_congr rfl fun w _ => integral_kpScaledIntegrand_comp _ _ _]
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v => IsTotallyComplex.isComplex v)
    _ _ fun w => rfl

end Integral

end Langlands.KazhdanPatterson
