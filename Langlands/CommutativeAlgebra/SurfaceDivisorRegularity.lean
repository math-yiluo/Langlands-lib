import Langlands.AlgebraicGeometry.NormalStalkValuationSubring
import Langlands.AnthropicFLT.Definitions.Def_AlgebraicGeometry_RegularLocalRingQuotientNonZeroDivisorAscent
import Langlands.CommutativeAlgebra.CompleteLocalNormalizationFinitenessProof
import StacksFrontier.RingTheory.DedekindDomain.ClosedSubsetFinite
import StacksFrontier.RingTheory.Localization.AtPrimeQuotient
import StacksFrontier.RingTheory.Nagata.N1

/-! # Regularity along a prime divisor on a Noetherian surface -/

noncomputable section

universe u

namespace Langlands.CommutativeAlgebra

open IsLocalRing

private theorem exists_denominator_of_localizedIdeal_le {A : Type u} [CommRing A]
    (M : Submonoid A) (S : Type u) [CommRing S] [Algebra A S] [IsLocalization M S]
    (I J : Ideal A) (hfg : I.FG) (hle : I.map (algebraMap A S) ≤ J.map (algebraMap A S)) :
    ∃ s : M, ∀ a ∈ I, (s : A) * a ∈ J := by
  classical
  obtain ⟨F, hF⟩ := hfg
  have h (a : F) : ∃ t : M, (t : A) * (a : A) ∈ J := by
    have ha : (a : A) ∈ I := hF ▸ Submodule.subset_span a.2
    obtain ⟨t, ht, ht'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S J a).mp
      (hle (Ideal.mem_map_of_mem _ ha))
    exact ⟨⟨t, ht⟩, ht'⟩
  choose t ht using h
  let s : M := ∏ a : F, t a
  refine ⟨s, fun a ha => ?_⟩
  rw [← hF] at ha
  refine Submodule.span_induction (p := fun b _ => (s : A) * b ∈ J) ?_ (by simp)
    (fun x y _ _ hx hy => by rw [mul_add]; exact J.add_mem hx hy)
    (fun c x _ hx => by simpa only [smul_eq_mul, mul_left_comm] using J.mul_mem_left c hx) ha
  intro x hx
  let a : F := ⟨x, hx⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ a)
  have hs : (s : A) = (t a : A) * (r : A) := congrArg Subtype.val hr
  rw [hs, mul_assoc, mul_left_comm]
  exact J.mul_mem_left _ (ht a)

/-- An ideal principal at a prime admits one numerator that generates the ideal at all
primes in a common principal open neighbourhood of that prime. -/
theorem exists_generator_on_neighbourhood {A : Type u} [CommRing A] [IsNoetherianRing A]
    (I P : Ideal A) [P.IsPrime]
    (hprincipal : (I.map (algebraMap A (Localization.AtPrime P))).IsPrincipal) :
    ∃ t ∈ I, ∃ s : P.primeCompl, ∀ q : Ideal A, ∀ [q.IsPrime], (s : A) ∉ q →
      I.map (algebraMap A (Localization.AtPrime q)) =
        Ideal.span {algebraMap A (Localization.AtPrime q) t} := by
  let S := Localization.AtPrime P
  obtain ⟨w, hw⟩ := hprincipal.principal
  have hwm : w ∈ I.map (algebraMap A S) := hw ▸ Ideal.subset_span (by simp)
  obtain ⟨⟨⟨t, ht⟩, d⟩, hd⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hwm
  let J : Ideal A := Ideal.span {t}
  have hJ (B : Type u) [CommRing B] [Algebra A B] :
      J.map (algebraMap A B) = Ideal.span {algebraMap A B t} := by
    simp only [J, Ideal.map_span, Set.image_singleton]
  have hIS : I.map (algebraMap A S) = J.map (algebraMap A S) := by
    rw [hJ, hw, ← hd, Ideal.span_singleton_mul_right_unit (IsLocalization.map_units S d)]
  obtain ⟨s, hs⟩ := exists_denominator_of_localizedIdeal_le P.primeCompl S I J
    I.fg_of_isNoetherianRing hIS.le
  refine ⟨t, ht, s, fun q _ hsq => ?_⟩
  rw [← hJ]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x hx => ?_)
    (Ideal.map_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)))
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl _ J x).mpr
    ⟨s, hsq, hs x hx⟩

private theorem regular_atPrime_of_integrallyClosed_away {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (hB : ringKrullDim B ≤ 1) {f : B} (hf : f ≠ 0)
    (hn : IsIntegrallyClosed (Localization.Away f)) (q : Ideal B) [q.IsPrime] (hq : f ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let S := Localization.Away f
  let T := Localization.AtPrime q
  let M := Submonoid.powers f
  let N := q.primeCompl
  have hMN : M ≤ N := Submonoid.powers_le.mpr hq
  let : Algebra S T := IsLocalization.localizationAlgebraOfSubmonoidLe S T M N hMN
  have : IsScalarTower B S T := IsLocalization.localization_isScalarTower_of_submonoid_le S T M N hMN
  have : IsLocalization (N.map (algebraMap B S)) T :=
    IsLocalization.isLocalization_of_submonoid_le S T M N hMN
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
  have hinj := IsLocalization.injective (S := S) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
  have : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization
    (M := N.map (algebraMap B S)) (S := T) (by
      rintro _ ⟨a, ha, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero (q.primeCompl_le_nonZeroDivisors ha))))
  have hdim : ringKrullDim T ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q T]
    exact (Ideal.height_le_ringKrullDim_of_ne_top ‹q.IsPrime›.ne_top).trans hB
  by_cases h : IsField T
  · let := h.toField
    exact inferInstanceAs (IsRegularLocalRing T)
  · have := Langlands.AlgebraicGeometry.discreteValuationRing_of_normal_dim_le_one hdim h
    exact inferInstanceAs (IsRegularLocalRing T)

/-- A one-dimensional affine domain of finite type over a field has a dense principal open
on which all local rings are regular, also over an imperfect field. -/
theorem exists_regular_principalOpen_curve (k B : Type u) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (hB : ringKrullDim B ≤ 1) :
    ∃ f : B, f ≠ 0 ∧ ∀ q : Ideal B, ∀ [q.IsPrime], f ∉ q → IsRegularLocalRing (Localization.AtPrime q) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsAdicComplete (maximalIdeal k) k := by rw [maximalIdeal_eq_bot]; infer_instance
  have hfin : StacksIsN1 B := completeLocalNormalizationFiniteness k B (FractionRing B)
  obtain ⟨f, hf, hn⟩ :=
    ((isN1_iff_exists_isIntegrallyClosed_away_and_forall_isN1_atPrime B).mp hfin).1
  exact ⟨f, hf, fun q _ hq => regular_atPrime_of_integrallyClosed_away hB hf hn q hq⟩

/-- On a prime divisor which is an affine curve over a field and is principal at its generic
point, the local rings of a Noetherian domain are regular except at finitely many points. -/
theorem finite_singularPoints_on_primeDivisor (A k : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field k] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥)
    (hprincipal : (P.map (algebraMap A (Localization.AtPrime P))).IsPrincipal)
    [Algebra k (A ⧸ P)] [Algebra.FiniteType k (A ⧸ P)] (hdim : ringKrullDim (A ⧸ P) ≤ 1) :
    {q : PrimeSpectrum (A ⧸ P) |
      ¬IsRegularLocalRing (Localization.AtPrime (q.asIdeal.comap (Ideal.Quotient.mk P)))}.Finite := by
  let D := A ⧸ P
  have : Ring.KrullDimLE 1 D := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff]
    exact_mod_cast hdim
  have : Ring.DimensionLEOne D := ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩
  obtain ⟨t, ht, s, hgen⟩ := exists_generator_on_neighbourhood P P hprincipal
  have ht0 : t ≠ 0 := by
    intro ht0
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
    have ha' := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime P)) ha
    rw [hgen P s.2, ht0, map_zero, Ideal.span_singleton_zero, Ideal.mem_bot] at ha'
    exact ha0 ((map_eq_zero_iff _ (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).mp ha')
  obtain ⟨f, hf, hreg⟩ := exists_regular_principalOpen_curve k D hdim
  let g : D := Ideal.Quotient.mk P s * f
  have hg : g ≠ 0 := mul_ne_zero (fun h => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)) hf
  refine (PrimeSpectrum.finite_zeroLocus (I := Ideal.span {g}) (by simpa using hg)).subset ?_
  intro q hsing
  by_contra hq
  have hgq : g ∉ q.asIdeal := fun hmem =>
    hq (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  let Q := q.asIdeal.comap (Ideal.Quotient.mk P)
  let S := Localization.AtPrime Q
  have hpQ : P ≤ Q := by
    intro a ha
    change Ideal.Quotient.mk P a ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact q.asIdeal.zero_mem
  have hsQ : (s : A) ∉ Q := fun h => hgq (q.asIdeal.mul_mem_right f h)
  have hfq : f ∉ q.asIdeal := fun h => hgq (q.asIdeal.mul_mem_left _ h)
  have := hreg q.asIdeal hfq
  have : IsLocalization.AtPrime (S ⧸ P.map (algebraMap A S)) q.asIdeal :=
    isLocalization_atPrime_quotient Q S P q.asIdeal rfl
  have hr : IsRegularLocalRing (S ⧸ P.map (algebraMap A S)) := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal) _).toRingEquiv
  have heq : P.map (algebraMap A S) = Ideal.span {algebraMap A S t} := hgen Q hsQ
  rw [heq] at hr
  apply hsing
  apply RegularLocalRingQuotientAscent.isRegularLocalRing_of_isRegularLocalRing_quotient
    (x := algebraMap A S t) _ _ hr
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q S]
    exact Ideal.mem_map_of_mem _ (hpQ ht)
  · exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors)).mpr ht0)

/-- On a normal affine surface flat and of finite type over a DVR, the closed fibre
contains only finitely many singular points of the total space. -/
theorem finite_singularPoints_closedFibre_dvr (R A : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.FiniteType R A] {ϖ : R} (hϖ : Irreducible ϖ)
    (hdim : ringKrullDim A ≤ 2) :
    {q : PrimeSpectrum A | algebraMap R A ϖ ∈ q.asIdeal ∧
      ¬IsRegularLocalRing (Localization.AtPrime q.asIdeal)}.Finite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let a := algebraMap R A ϖ
  have ha : a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hϖ.ne_zero
  let I : Ideal A := Ideal.span {a}
  have hcurve : ringKrullDim (A ⧸ I) ≤ 1 := by
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    exact (ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_of_ne_zero ha)).trans (by simpa only [one_add_one_eq_two] using hdim)
  let Z (P : Ideal A) := {q : PrimeSpectrum A | P ≤ q.asIdeal ∧
    ¬IsRegularLocalRing (Localization.AtPrime q.asIdeal)}
  have hZ (P : Ideal A) (hP : P ∈ I.minimalPrimes) : (Z P).Finite := by
    have := hP.isPrime
    have haP : a ∈ P := hP.le (Ideal.subset_span (by simp))
    have hp0 : P ≠ ⊥ := fun he => ha (he ▸ haP : a ∈ (⊥ : Ideal A))
    let D := A ⧸ P
    let ψ := (Ideal.Quotient.mk P).comp (algebraMap R A)
    have hker : maximalIdeal R ≤ RingHom.ker ψ := by
      rw [hϖ.maximalIdeal_eq, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr haP
    let : Algebra (ResidueField R) D := (Ideal.Quotient.lift (maximalIdeal R) ψ hker).toAlgebra
    have : IsScalarTower R (ResidueField R) D := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.FiniteType R D := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
    have : Algebra.FiniteType (ResidueField R) D := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
    have hd : ringKrullDim D ≤ 1 :=
      (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hP.le)).trans hcurve
    let T := Localization.AtPrime P
    have hT : ringKrullDim T ≤ 1 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P T]
      exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I P hP
    have : IsIntegrallyClosed T := isIntegrallyClosed_of_isLocalization
      (S := T) (M := P.primeCompl) P.primeCompl_le_nonZeroDivisors
    have : IsPrincipalIdealRing T := by
      by_cases h : IsField T
      · let := h.toField
        infer_instance
      · have := Langlands.AlgebraicGeometry.discreteValuationRing_of_normal_dim_le_one hT h
        infer_instance
    have hfinite := finite_singularPoints_on_primeDivisor A (ResidueField R) P hp0
      (IsPrincipalIdealRing.principal _) hd
    refine (hfinite.image (PrimeSpectrum.comap (Ideal.Quotient.mk P))).subset ?_
    intro q hq
    have hm : q ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P)) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      exact hq.1
    obtain ⟨q', rfl⟩ := hm
    exact ⟨q', hq.2, rfl⟩
  refine ((Ideal.finite_minimalPrimes_of_isNoetherianRing A I).biUnion hZ).subset ?_
  intro q hq
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le
    (show I ≤ q.asIdeal from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq.1))
  exact Set.mem_iUnion₂.mpr ⟨P, hP, hPq, hq.2⟩

end Langlands.CommutativeAlgebra
