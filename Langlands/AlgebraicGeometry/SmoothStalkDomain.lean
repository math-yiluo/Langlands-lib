import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Smooth.IntegralClosure

/-! # Domains on the smooth locus over a field -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.AlgebraicGeometry

private theorem mem_algebraMap_range_of_isIntegral_tensor
    (R A : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [Algebra R A]
    (hs : Function.Surjective (TensorProduct.toIntegralClosure R A (FractionRing R)))
    {x : A ⊗[R] FractionRing R} (hx : IsIntegral A x) :
    ∃ a : A, algebraMap A _ a = x := by
  obtain ⟨z, hz⟩ := hs ⟨x, hx⟩
  have hz' : (TensorProduct.toIntegralClosure R A (FractionRing R) z).1 = x :=
    congrArg Subtype.val hz
  rw [← hz']
  clear hz' hz hx x
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hw
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]; rfl⟩
  | tmul a t =>
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp t.2
    refine ⟨r • a, ?_⟩
    change (r • a) ⊗ₜ[R] (1 : FractionRing R) = a ⊗ₜ[R] (t : FractionRing R)
    rw [TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hr]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private theorem isDomain_localization_of_etale
    (R A : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) := by
  classical
  let S := Localization.AtPrime q
  let K := FractionRing R
  let T := S ⊗[R] K
  have : Algebra.EssFiniteType K T :=
    (Algebra.EssFiniteType.iff_of_algEquiv (Algebra.TensorProduct.commRight R K S)).mp
      inferInstance
  have : Algebra.FormallyUnramified K T :=
    Algebra.FormallyUnramified.of_equiv (Algebra.TensorProduct.commRight R K S)
  have : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
  have : IsArtinianRing T := IsArtinianRing.of_finite K T
  have : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  let ι := algebraMap S T
  have hinj : Function.Injective ι :=
    Algebra.TensorProduct.includeLeft_injective (S := S) (IsFractionRing.injective R K)
  have hcomparison : Function.Surjective (TensorProduct.toIntegralClosure R S K) :=
    (TensorProduct.toIntegralClosure_bijective_of_tower (S := A)
      (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := A) (B := K))
      (TensorProduct.toIntegralClosure_bijective_of_isLocalization
        (S := S) (B := A ⊗[R] K) q.primeCompl)).surjective
  have hnoZeroDivisors : NoZeroDivisors S := by
    constructor
    intro a b hab
    let e := (IsArtinianRing.equivPi T).toRingEquiv
    let support : ∀ i : MaximalSpectrum T, T ⧸ i.asIdeal :=
      fun i ↦ if e (ι a) i = 0 then 0 else 1
    let t := e.symm support
    have ht : t * t = t := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply]
      funext i
      change support i * support i = support i
      simp only [support]
      split <;> simp
    have hta : t * ι a = ι a := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply]
      funext i
      change support i * e (ι a) i = e (ι a) i
      by_cases ha : e (ι a) i = 0 <;> simp [support, ha]
    have htb : t * ι b = 0 := by
      have h := congrArg (fun x : S ↦ e (ι x)) hab
      rw [map_mul, map_mul, map_zero, map_zero] at h
      apply e.injective
      rw [map_mul, e.apply_symm_apply, map_zero]
      funext i
      change support i * e (ι b) i = 0
      by_cases ha : e (ι a) i = 0
      · simp [support, ha]
      · let : Field (T ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
        have hb := (mul_eq_zero.mp (congrFun h i)).resolve_left ha
        simp [support, ha, hb]
    have hIntegral : IsIntegral S t := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by simp), ?_⟩
      simp [pow_two, ht]
    obtain ⟨c, hc⟩ := mem_algebraMap_range_of_isIntegral_tensor R S hcomparison hIntegral
    have hcc : c * c = c := hinj (by rw [map_mul, hc, ht])
    have hca : c * a = a := hinj (by rw [map_mul, hc, hta])
    have hcb : c * b = 0 := hinj (by rw [map_mul, hc, htb, map_zero])
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self c with h | h
    · have h1 : c = 1 := h.mul_right_inj.mp (hcc.trans (mul_one c).symm)
      exact Or.inr (by simpa [h1] using hcb)
    · have h0 : c = 0 := h.mul_left_inj.mp (by rw [mul_sub, mul_one, hcc, sub_self, zero_mul])
      exact Or.inl (by simpa [h0] using hca.symm)
  exact NoZeroDivisors.to_isDomain S

private theorem isDomain_localization_of_smooth
    (k A : Type*) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (p : Ideal A) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
  obtain ⟨a, ha, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  let R := MvPolynomial (Fin n) k
  let B := Localization.Away a
  let q := p.map (algebraMap A B)
  have hDisjoint : Disjoint ((Submonoid.powers a : Submonoid A) : Set A) (p : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime a).mpr ha
  have : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers a) B p ‹_› hDisjoint
  have : IsDomain (Localization.AtPrime q) := isDomain_localization_of_etale R B q
  have hq : q.comap (algebraMap A B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers a) B ‹_› hDisjoint
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers a) q
  let x : PrimeSpectrum A := ⟨q.comap (algebraMap A B), inferInstance⟩
  let y : PrimeSpectrum A := ⟨p, inferInstance⟩
  have hxy : x = y := PrimeSpectrum.ext hq
  have hDomain : IsDomain (Localization.AtPrime x.asIdeal) :=
    e.toRingEquiv.toMulEquiv.isDomain _
  exact Eq.mp (congrArg (fun z : PrimeSpectrum A ↦ IsDomain (Localization.AtPrime z.asIdeal)) hxy)
    hDomain

/-- Every stalk at a smooth point of a scheme locally of finite presentation over a field
is a domain. -/
theorem isDomain_stalk_of_mem_smoothLocus
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFinitePresentation f] {x : X} (hx : x ∈ f.smoothLocus) :
    IsDomain (X.presheaf.stalk x) := by
  obtain ⟨U, _, V, hV, hVU, hxV, hSmooth⟩ :=
    exists_smooth_of_formallySmooth_stalk f x (Scheme.Hom.mem_smoothLocus.mp hx)
  have hU : U = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    rw [Subsingleton.elim y (f x)]
    exact hVU hxV
  subst U
  have hField : IsField Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)
  let : Field Γ(Spec (.of k), ⊤) := hField.toField
  algebraize [(f.appLE ⊤ V hVU).hom]
  let p := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : p.IsPrime := (hV.primeIdealOf ⟨x, hxV⟩).isPrime
  have : IsDomain (Localization.AtPrime p) := isDomain_localization_of_smooth Γ(Spec (.of k), ⊤) _ p
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  exact (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
    (X.presheaf.stalk x)).symm.toRingEquiv.toMulEquiv.isDomain _

end Langlands.AlgebraicGeometry
