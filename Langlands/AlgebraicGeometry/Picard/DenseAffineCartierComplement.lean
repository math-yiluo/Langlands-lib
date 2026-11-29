import Langlands.AlgebraicGeometry.FactorialAffineComplement
import Langlands.AlgebraicGeometry.LocalDomainIntegralComponents
import Langlands.AlgebraicGeometry.Picard.LocalEquationCartier
import Langlands.AlgebraicGeometry.Picard.PrincipalLocalization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Nilpotent.Lemmas

/-! # Cartier divisors complementary to dense affine opens -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.Picard

open PrimeDivisor

private theorem radical_isPrincipal_of_minimalPrimes {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A] (J : Ideal A)
    (h : ∀ p : J.minimalPrimes, ∃ a : A, a ≠ 0 ∧ p.1 = Ideal.span {a}) :
    J.radical.IsPrincipal := by
  classical
  let : Fintype J.minimalPrimes := J.finite_minimalPrimes_of_isNoetherianRing.fintype
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  choose a ha0 ha using h
  let b := ∏ p, a p
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ ha0 p
  have hz : PrimeSpectrum.zeroLocus (J : Set A) =
      PrimeSpectrum.zeroLocus ((Ideal.span {b} : Ideal A) : Set A) := by
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
    have := p.isPrime
    rw [show b = ∏ q : J.minimalPrimes, a q from rfl, Ideal.IsPrime.prod_mem_iff]
    constructor
    · intro hp
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hp
      let q' : J.minimalPrimes := ⟨q, hq⟩
      refine ⟨q', Finset.mem_univ _, hqp ?_⟩
      change a q' ∈ q
      rw [show q = Ideal.span {a q'} from ha q']
      exact Ideal.mem_span_singleton_self _
    · rintro ⟨q, _, hq⟩
      have hle : Ideal.span {a q} ≤ p.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hq
      exact q.2.le.trans ((ha q).symm ▸ hle)
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hz,
    PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, Ideal.radical_span_singleton_eq_span_radical hb]
  exact ⟨_, rfl⟩

private theorem exists_domain_affineOpen {X : Scheme.{u}} [NoetherianSpace X]
    (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ IsDomain Γ(X, U.1) := by
  obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
    isIrreducible_singleton
  let W := integralComponentOpen X hdom ⟨C, hC⟩
  have : IsIntegral W.toScheme := isIntegral_integralComponentOpen X hdom ⟨C, hC⟩
  let x' : W.toScheme := ⟨x, hxC (Set.mem_singleton x)⟩
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x' ∈ (⊤ : W.toScheme.Opens) from trivial)
  have : Nonempty V := ⟨⟨x', hxV⟩⟩
  exact ⟨⟨W.ι ''ᵁ V, hV.image_of_isOpenImmersion _⟩, ⟨x', hxV, rfl⟩,
    (W.ι.appIso V).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _⟩

private theorem exists_generator_minimalPrime {X : Scheme.{u}} [X.IsSeparated]
    (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hUFD : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))
    {W : X.Opens} (hW : IsAffineOpen W) {x : X} (J : Ideal (X.presheaf.stalk x))
    (hJ : J ≠ ⊥) (hzero : ∀ q : Spec (X.presheaf.stalk x),
      J ≤ q.asIdeal ↔ X.fromSpecStalk x q ∉ W)
    (P : J.minimalPrimes) :
    ∃ a : X.presheaf.stalk x, a ≠ 0 ∧ P.1 = Ideal.span {a} := by
  let O := X.presheaf.stalk x
  have : IsDomain O := hdom x
  have : UniqueFactorizationMonoid O := hUFD x
  let f := X.fromSpecStalk x
  let q : PrimeSpectrum O := ⟨P.1, P.2.isPrime⟩
  have hP : P.1 ≠ ⊥ := fun h ↦ hJ (le_bot_iff.mp (h ▸ P.2.le))
  obtain ⟨a, haP, ha⟩ := P.2.isPrime.exists_mem_prime_of_ne_bot hP
  refine ⟨a, ha.ne_zero, ?_⟩
  let r : PrimeSpectrum O := ⟨Ideal.span {a}, (Ideal.span_singleton_prime ha.ne_zero).mpr ha⟩
  have hr0 : (⊥ : PrimeSpectrum O) ≠ r := by
    intro h
    have h' : (⊥ : Ideal O) = Ideal.span {a} := congrArg PrimeSpectrum.asIdeal h
    exact ha.ne_zero (Ideal.mem_bot.mp (h'.symm ▸ Ideal.mem_span_singleton_self a))
  have hrq : r ≤ q := (Ideal.span_singleton_le_iff_mem _).mpr haP
  by_contra hqr
  have hqr' : r ≠ q := fun h ↦ hqr (congrArg PrimeSpectrum.asIdeal h.symm)
  have hqW : f q ∉ W := (hzero q).mp P.2.le
  have hgen (y : X) (hy : y ⤳ f q) (hyq : y ≠ f q) : y ∈ W := by
    have hyr : y ∈ Set.range f := by
      rw [Scheme.range_fromSpecStalk]
      exact hy.trans (((IsLocalRing.specializes_closedPoint q).map f.continuous).trans
        (specializes_of_eq Scheme.fromSpecStalk_closedPoint))
    obtain ⟨s, rfl⟩ := hyr
    by_contra hs
    have hsq : s.asIdeal ≤ q.asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr (f.isEmbedding.specializes_iff.mp hy)
    have hqs : q.asIdeal ≤ s.asIdeal := P.2.2 ⟨s.isPrime, (hzero s).mpr hs⟩ hsq
    exact hyq (congrArg (fun z : PrimeSpectrum O ↦ f z) (PrimeSpectrum.ext (le_antisymm hsq hqs)))
  have := hdom (f q)
  have := hUFD (f q)
  exact FactorialAffineComplement.false_of_generization_chain hW hqW hgen
    (((PrimeSpectrum.le_iff_specializes _ _).mp (bot_le (a := r))).map f.continuous)
    (((PrimeSpectrum.le_iff_specializes _ _).mp hrq).map f.continuous)
    (fun h ↦ hr0 (f.isEmbedding.injective h)) (fun h ↦ hqr' (f.isEmbedding.injective h))

/-- The reduced complement of a dense affine open in a separated Noetherian scheme
with factorial domain stalks is effective Cartier. -/
def DenseAffineCartierComplementStatement : Prop :=
  ∀ {X : Scheme.{u}} [IsNoetherian X] [X.IsSeparated],
    (∀ x : X, IsDomain (X.presheaf.stalk x)) →
    (∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) →
    ∀ {W : X.Opens}, IsAffineOpen W → Dense (W : Set X) →
    IsEffectiveCartierIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl⟩)

/-- The Cartier complement theorem for dense affine opens. -/
theorem denseAffineComplement_isEffectiveCartierIdeal :
    DenseAffineCartierComplementStatement.{u} := by
  classical
  intro X _ _ hdom hUFD W hW hdense
  let Z : Closeds X := ⟨(W : Set X)ᶜ, W.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply LocalEquationCartier.isEffectiveCartierIdeal_of_local I
  intro x
  obtain ⟨U, hxU, hΓ⟩ := exists_domain_affineOpen hdom x
  let A := X.presheaf.stalk x
  have := hdom x
  have := hUFD x
  let p := U.2.primeIdealOf ⟨x, hxU⟩
  let : Algebra Γ(X, U) A := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
  let := U.2.isLocalization_stalk ⟨x, hxU⟩
  let J := (I.ideal U).map (algebraMap Γ(X, U) A)
  have hzero (q : Spec A) : J ≤ q.asIdeal ↔ X.fromSpecStalk x q ∉ W := by
    rw [Ideal.map_le_iff_le_comap, ← U.2.fromSpecStalk_eq_fromSpecStalk hxU,
      IsAffineOpen.fromSpecStalk, Scheme.Hom.comp_apply]
    change I.ideal U ≤ (Spec.map (X.presheaf.germ U.1 x hxU) q).asIdeal ↔ _
    rw [← SetLike.coe_subset_coe, ← PrimeSpectrum.mem_zeroLocus]
    change Spec.map (X.presheaf.germ U.1 x hxU) q ∈
        PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' Z) : Set _) ↔ _
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, (Z.isClosed.preimage U.2.fromSpec.continuous).closure_eq]
    rfl
  have hUrad : (I.ideal U).radical = I.ideal U := by
    change (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' Z)).radical = _
    rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, (Z.isClosed.preimage U.2.fromSpec.continuous).closure_eq]
    rfl
  have hJrad : J.radical = J := by
    dsimp only [J]
    rw [← IsLocalization.map_radical p.asIdeal.primeCompl, hUrad]
  have hJ0 : J ≠ ⊥ := by
    obtain ⟨y, hyU, hyW⟩ := hdense.inter_open_nonempty U.1 U.1.isOpen ⟨x, hxU⟩
    have hj : I.ideal U ≠ ⊥ := by
      intro h
      have hE : y ∈ I.support := (Scheme.IdealSheafData.mem_support_iff_of_mem hyU).mpr
        (by simp [h, Scheme.mem_zeroLocus_iff])
      exact hE hyW
    apply hj.imp
    exact (Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective A
      (Ideal.primeCompl_le_nonZeroDivisors p.asIdeal))).mp
  have hprin := radical_isPrincipal_of_minimalPrimes J
    (exists_generator_minimalPrime hdom hUFD hW J hJ0 hzero)
  rw [hJrad] at hprin
  obtain ⟨g, hg, hgen⟩ := exists_numerator_generator p.asIdeal.primeCompl A (I.ideal U) hprin
  have hg0 : g ≠ 0 := by
    intro hz
    exact hJ0 (by simpa only [hz, map_zero, Ideal.span_singleton_zero] using hgen)
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨f, hf, hsmall⟩ := exists_principal_neighborhood p.asIdeal.primeCompl A
    (I.ideal U) (Ideal.fg_of_isNoetherianRing _) g hg hgen
  have hxf : x ∈ X.basicOpen f := by
    have hx' : U.2.fromSpec p ∈ X.basicOpen f := by
      rw [← U.2.fromSpec_image_basicOpen]
      exact ⟨p, hf, rfl⟩
    simpa only [p, U.2.fromSpec_primeIdealOf] using hx'
  let s := algebraMap Γ(X, U) Γ(X, X.basicOpen f) g
  let := U.2.isLocalization_basicOpen f
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ p.asIdeal.zero_mem)
  have : IsDomain Γ(X, X.basicOpen f) := IsLocalization.Away.isDomain _ hf0
  have hs0 : s ≠ 0 := by
    intro hs
    apply hg0
    exact (IsLocalization.injective Γ(X, X.basicOpen f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf0))
      (hs.trans (map_zero (algebraMap Γ(X, U) Γ(X, X.basicOpen f))).symm)
  refine ⟨X.affineBasicOpen (U := U) f, hxf, s, ?_, ?_⟩
  · rw [← I.map_ideal_basicOpen U f]
    change (I.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) = Ideal.span {s}
    exact hsmall Γ(X, X.basicOpen f) (IsLocalization.Away.algebraMap_isUnit f)
  · change IsSMulRegular Γ(X, X.basicOpen f) s
    exact IsSMulRegular.of_ne_zero hs0

end Langlands.AlgebraicGeometry.Picard
