import Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion
import Langlands.CommutativeAlgebra.Popescu.PopescuFactorizationProof
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
import StacksFrontier.RingTheory.Smooth.Normal

/-
The cleared-denominator argument adapts the proof in AxiomMath/Stacks,
`StacksFrontier/RingTheory/IntegrallyClosed/Defs.lean` at c496df0d9beea9deaeabcea8492605f9a0a2313b.
Distributed under the Apache License, Version 2.0. See `licenses/Stacks/LICENSE`.
The local factors here are obtained from Popescu's theorem.
-/

/-! # Normal local rings along a regular morphism -/

noncomputable section

universe u

open IsLocalRing

namespace Langlands.CommutativeAlgebra

/-- The extension of a map into a local ring to the local ring at the inverse image of the
closed point. -/
def liftToLocalTarget {P S : Type u} [CommRing P] [CommRing S] [IsLocalRing S]
    (g : P →+* S) : Localization.AtPrime ((maximalIdeal S).comap g) →+* S :=
  IsLocalization.lift (M := ((maximalIdeal S).comap g).primeCompl) (g := g)
    (fun w => notMem_maximalIdeal.mp w.2)

/-- The localized map agrees with the given map on the original ring. -/
theorem liftToLocalTarget_comp {P S : Type u} [CommRing P] [CommRing S] [IsLocalRing S]
    (g : P →+* S) : (liftToLocalTarget g).comp (algebraMap P _) = g :=
  IsLocalization.lift_comp _

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R]
  [IsNoetherianRing S] [Algebra R S] [IsLocalRing S]

/-- Every finite type subalgebra of the local target of a regular map from a normal ring factors
through an integrally closed domain. -/
theorem exists_normalDomain_factor_of_regularAlgebra (hR : IsNormalRing R)
    (h : RegularAlgebra R S) (C : Subalgebra R S) [Algebra.FiniteType R C] :
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsIntegrallyClosed D)
      (i : C →+* D) (v : D →+* S), v.comp i = C.val.toRingHom := by
  obtain ⟨P, _, _, hsm, i, v, hiv⟩ := Popescu.popescuFactorization R S h C C.val
  let q := (maximalIdeal S).comap v.toRingHom
  let D := Localization.AtPrime q
  obtain ⟨hd, hn⟩ := (Algebra.isNormalRing_of_smooth R P hR).atPrime q D
  refine ⟨D, inferInstance, hd, hn, (algebraMap P D).comp i.toRingHom,
    liftToLocalTarget v.toRingHom, ?_⟩
  rw [← RingHom.comp_assoc, liftToLocalTarget_comp]
  exact congrArg AlgHom.toRingHom hiv

private theorem isDomain_localTarget_of_regularAlgebra (hR : IsNormalRing R)
    (h : RegularAlgebra R S) : IsDomain S := by
  classical
  have : NoZeroDivisors S := by
    refine ⟨fun {a b} hab => ?_⟩
    let t : Finset S := {a, b}
    let C := Algebra.adjoin R (t : Set S)
    let a' : C := ⟨a, Algebra.subset_adjoin (by simp [t])⟩
    let b' : C := ⟨b, Algebra.subset_adjoin (by simp [t])⟩
    obtain ⟨D, _, _, _, i, v, hi⟩ := exists_normalDomain_factor_of_regularAlgebra hR h C
    have hz : a' * b' = 0 := Subtype.ext hab
    have hd : i a' * i b' = 0 := by rw [← map_mul, hz, map_zero]
    rcases mul_eq_zero.mp hd with ha | hb
    · left
      change C.val.toRingHom a' = 0
      simpa only [RingHom.comp_apply, ha, map_zero] using (RingHom.congr_fun hi a').symm
    · right
      change C.val.toRingHom b' = 0
      simpa only [RingHom.comp_apply, hb, map_zero] using (RingHom.congr_fun hi b').symm
  exact NoZeroDivisors.to_isDomain _

/-- Normality ascends along a regular map of Noetherian rings with local target. -/
theorem isNormalRing_localTarget_of_regularAlgebra (hR : IsNormalRing R)
    (h : RegularAlgebra R S) : IsNormalRing S := by
  classical
  have : IsDomain S := isDomain_localTarget_of_regularAlgebra hR h
  suffices IsIntegrallyClosed S from IsNormalRing.of_isIntegrallyClosed S
  rw [isIntegrallyClosed_iff (FractionRing S)]
  rintro x ⟨p, hp, hx⟩
  obtain ⟨a, b, hb, hxab⟩ := IsFractionRing.div_surjective (A := S) x
  have hzero : (p.scaleRoots b).eval a = 0 := by
    have hinj := IsFractionRing.injective S (FractionRing S)
    have he := Polynomial.scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero hinj (hxab ▸ hx) hb
    rwa [Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj] at he
  let t := insert a (insert b (p.support.image p.coeff))
  let C := Algebra.adjoin R (t : Set S)
  let a' : C := ⟨a, Algebra.subset_adjoin (Finset.mem_insert_self _ _)⟩
  let b' : C := ⟨b, Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  have hlift : p ∈ Polynomial.lifts C.val.toRingHom := by
    refine (Polynomial.lifts_iff_coeff_lifts p).mpr fun n => ?_
    by_cases hn : n ∈ p.support
    · exact ⟨⟨p.coeff n, Algebra.subset_adjoin (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem p.coeff hn)))⟩, rfl⟩
    · exact ⟨0, by rw [map_zero, Polynomial.notMem_support_iff.mp hn]⟩
  obtain ⟨q, hq, -, hmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hp
  have hz : (q.scaleRoots b').eval a' = 0 := by
    apply Subtype.ext
    change C.val.toRingHom ((q.scaleRoots b').eval a') = 0
    rw [← Polynomial.eval_map_apply, Polynomial.map_scaleRoots _ _ _
      (by simp [hmonic.leadingCoeff]), hq]
    exact hzero
  obtain ⟨D, _, _, _, i, v, hi⟩ := exists_normalDomain_factor_of_regularAlgebra hR h C
  have he : ((q.map i).scaleRoots (i b')).eval (i a') = 0 := by
    rw [← Polynomial.map_scaleRoots _ _ _ (by simp [hmonic.leadingCoeff]),
      Polynomial.eval_map_apply, hz, map_zero]
  have hvb : v (i b') = b := RingHom.congr_fun hi b'
  have hb' : i b' ≠ 0 := fun h => (nonZeroDivisors.ne_zero hb) (by rw [← hvb, h, map_zero])
  obtain ⟨y, hy⟩ := exists_mul_eq_of_scaleRoots_eval_eq_zero (hmonic.map i)
    (mem_nonZeroDivisors_of_ne_zero hb') he
  have hva : v (i a') = a := RingHom.congr_fun hi a'
  have hy' : v y * b = a := by rw [← hvb, ← map_mul, hy, hva]
  refine ⟨v y, ?_⟩
  have hbK : algebraMap S (FractionRing S) b ≠ 0 := by
    simpa only [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff] using nonZeroDivisors.ne_zero hb
  rw [← hxab, ← hy', map_mul, mul_div_cancel_right₀ _ hbK]

/-- Completion of a local ring can be computed after localizing at its maximal ideal.
The equivalence is induced on the quotient towers by the canonical localization isomorphism. -/
def maximalLocalizationCompletionEquiv (A : Type u) [CommRing A] [IsLocalRing A] :
    let T := Localization.AtPrime (maximalIdeal A)
    AdicCompletion (maximalIdeal T) T ≃ₐ[A] AdicCompletion (maximalIdeal A) A := by
  let m := maximalIdeal A
  let T := Localization.AtPrime m
  have : IsLocalization m.primeCompl A := IsLocalization.self fun x hx => notMem_maximalIdeal.mp hx
  let e := IsLocalization.algEquiv m.primeCompl T A
  let eQ (n : ℕ) := Ideal.quotientEquivAlg (maximalIdeal T ^ n) (m ^ n) e (by
    rw [Ideal.map_pow]
    exact congrArg (· ^ n) (map_maximalIdeal_of_surjective (e : T →+* A) e.surjective).symm)
  exact FormallySmoothLocalCompletion.adicCompletionAlgEquiv (maximalIdeal T) m eQ
    (fun h x => by obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)

/-- The completion at the maximal ideal of a normal local G-ring is normal. -/
theorem isNormalRing_completion_of_isGRing (A : Type u) [CommRing A] [IsLocalRing A]
    (hG : IsGRing A) (hn : IsNormalRing A) :
    IsNormalRing (AdicCompletion (maximalIdeal A) A) := by
  have := hG.isNoetherianRing
  let m := maximalIdeal A
  let T := Localization.AtPrime m
  have hT : IsNormalRing T := hn.isLocalization m.primeCompl T
  have hcomp := isNormalRing_localTarget_of_regularAlgebra hT (hG.regularAlgebra_completion m)
  exact IsNormalRing.congr (maximalLocalizationCompletionEquiv A).toRingEquiv hcomp

/-- An algebra isomorphic to its base as an algebra has geometrically regular fibres. -/
theorem regularAlgebra_of_equiv (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (e : A ≃ₐ[A] B) : RegularAlgebra A B := by
  refine ⟨Module.Flat.of_linearEquiv e.symm.toLinearEquiv, fun p _ => ?_⟩
  exact (geometricallyRegular_self p.ResidueField).of_algEquiv
    ((Algebra.TensorProduct.rid A p.ResidueField p.ResidueField).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : p.ResidueField ≃ₐ[p.ResidueField] p.ResidueField) e))

/-- A complete DVR has geometrically regular formal fibres. Its two local rings are its fraction
field and the DVR itself, and both are already complete at their maximal ideals. -/
theorem isGRing_completeDvr (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (maximalIdeal A) A] : IsGRing A := by
  refine ⟨inferInstance, fun p hp => ?_⟩
  let T := Localization.AtPrime p
  have : IsAdicComplete (maximalIdeal T) T := by
    by_cases h0 : p = ⊥
    · have hM : p.primeCompl = nonZeroDivisors A := by
        ext r
        change r ∉ p ↔ r ∈ nonZeroDivisors A
        rw [h0]
        simp [mem_nonZeroDivisors_iff_ne_zero]
      have : IsLocalization (nonZeroDivisors A) T := hM ▸ (inferInstance : IsLocalization p.primeCompl T)
      let : Field T := IsFractionRing.toField A
      rw [IsLocalRing.maximalIdeal_eq_bot]
      infer_instance
    · obtain ⟨_, P, _, hP⟩ := (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime A).mp inferInstance
      have he : p = maximalIdeal A := (hP _ ⟨h0, hp⟩).trans
        (hP _ ⟨IsDiscreteValuationRing.not_a_field A, (maximalIdeal.isMaximal A).isPrime⟩).symm
      have : IsLocalization p.primeCompl A := IsLocalization.self fun x hx =>
        notMem_maximalIdeal.mp (show x ∉ maximalIdeal A from he ▸ hx)
      let e := (IsLocalization.algEquiv p.primeCompl A T).toRingEquiv
      simpa only [map_ringEquiv_maximalIdeal] using
        (IsAdicComplete.congr_ringEquiv (maximalIdeal A) e).mpr
          (inferInstance : IsAdicComplete (maximalIdeal A) A)
  exact regularAlgebra_of_equiv T _ (AdicCompletion.ofAlgEquiv (maximalIdeal T))

end Langlands.CommutativeAlgebra
