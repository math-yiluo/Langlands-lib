import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Support

/-! # Finite ring extensions with quotient supported at one point -/

universe u v w

open IsLocalRing
open scoped TensorProduct

noncomputable section

namespace Langlands.AlgebraicGeometry

variable (A : Type u) [CommRing A] (B : Type v) [CommRing B] [Algebra A B]

/-- The cokernel of an algebra's structure map, as a module over the base ring. -/
abbrev finiteExtensionQuotient : Type v := B ⧸ (Algebra.linearMap A B).range

/-- If the localized algebra map is surjective on a basic neighbourhood of every
prime other than `p`, its quotient is supported at `p`. -/
theorem finiteExtensionQuotient_support_subset_of_conductorPowers (p : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≠ p → ∃ a : A, a ∉ q.asIdeal ∧
      ∀ b : B, ∃ c : A, ∃ n : ℕ, algebraMap A B c = algebraMap A B a ^ n * b) :
    Module.support A (finiteExtensionQuotient A B) ⊆ {p} := by
  intro q hq
  change q = p
  by_contra hne
  obtain ⟨a, haq, hsurj⟩ := h q hne
  apply (Module.notMem_support_iff'.mpr ?_) hq
  intro x
  let S := (Algebra.linearMap A B).range
  obtain ⟨b, rfl⟩ := S.mkQ_surjective x
  obtain ⟨c, n, hcn⟩ := hsurj b
  refine ⟨a ^ n, fun hn ↦ haq (q.isPrime.mem_of_pow_mem n hn), ?_⟩
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero S).mpr
  refine ⟨c, ?_⟩
  change algebraMap A B c = (a ^ n) • b
  rwa [Algebra.smul_def, map_pow]

/-- Localization at a prime is injective on any module whose support is contained
in that prime alone. -/
theorem injective_localizedModule_of_support_subset_prime (p : PrimeSpectrum A)
    (M : Type w) [AddCommGroup M] [Module A M] (hM : Module.support A M ⊆ {p}) :
    Function.Injective (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨s, hs, hsx⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp hx
  by_contra hne
  let I := (Submodule.span A ({x} : Set M)).annihilator
  have hI : I ≠ ⊤ := by
    intro h
    have ho : (1 : A) ∈ I := by rw [h]; trivial
    exact hne (by simpa using (Submodule.mem_annihilator_span_singleton x 1).mp ho)
  obtain ⟨q, hq, hIq⟩ := Ideal.exists_le_maximal I hI
  have hqp : (⟨q, hq.isPrime⟩ : PrimeSpectrum A) = p :=
    hM (Module.mem_support_iff_exists_annihilator.mpr ⟨x, hIq⟩)
  have he : q = p.asIdeal := congrArg PrimeSpectrum.asIdeal hqp
  exact hs (he ▸ hIq ((Submodule.mem_annihilator_span_singleton x s).mpr hsx))

/-- The completion at the maximal ideal of the localization at a prime. -/
abbrev primeLocalCompletion (p : PrimeSpectrum A) : Type u :=
  AdicCompletion (maximalIdeal (Localization.AtPrime p.asIdeal)) (Localization.AtPrime p.asIdeal)

/-- Completion after localization at a prime is injective on modules supported at
that prime, by injectivity of localization and faithful flatness of local completion. -/
theorem injective_one_tmul_primeLocalCompletion [IsNoetherianRing A] (p : PrimeSpectrum A)
    (M : Type w) [AddCommGroup M] [Module A M] (hM : Module.support A M ⊆ {p}) :
    Function.Injective (TensorProduct.mk A (primeLocalCompletion A p) M 1) := by
  let L := Localization.AtPrime p.asIdeal
  let C := primeLocalCompletion A p
  let S := p.asIdeal.primeCompl
  let Mₚ := L ⊗[A] M
  let e := IsLocalizedModule.linearEquiv S (TensorProduct.mk A L M 1)
    (LocalizedModule.mkLinearMap S M)
  have hL : Function.Injective (TensorProduct.mk A L M 1) := by
    intro x y he
    exact injective_localizedModule_of_support_subset_prime A p M hM (by
      simpa only [e, IsLocalizedModule.linearEquiv_apply] using congrArg e he)
  haveI : Module.FaithfullyFlat L C := .of_flat_of_isLocalHom
  let E := TensorProduct.AlgebraTensorModule.cancelBaseChange A L C C M
  intro x y h
  apply hL
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := L) (B := C) Mₚ
  simpa only [TensorProduct.mk_apply, E, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
    using congrArg E.symm h

/-- After local completion at the only point in the support, the completed structure
map can contain an original element only if that element is already in its image. -/
theorem mem_range_of_one_tmul_mem_range_primeLocalCompletion [IsNoetherianRing A]
    (p : PrimeSpectrum A) (hM : Module.support A (finiteExtensionQuotient A B) ⊆ {p})
    (b : B) (hb : ∃ c : primeLocalCompletion A p,
      algebraMap _ (primeLocalCompletion A p ⊗[A] B) c = (1 : primeLocalCompletion A p) ⊗ₜ[A] b) :
    ∃ a : A, algebraMap A B a = b := by
  let C := primeLocalCompletion A p
  let S := (Algebra.linearMap A B).range
  let f := S.mkQ.lTensor C
  obtain ⟨c, hc⟩ := hb
  change c ⊗ₜ[A] (1 : B) = (1 : C) ⊗ₜ[A] b at hc
  have h1 : S.mkQ (1 : B) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr ⟨1, (algebraMap A B).map_one⟩
  have h0 : (1 : C) ⊗ₜ[A] (S.mkQ b) = 0 := by
    have h := congrArg f hc.symm
    simpa [f, h1] using h
  have hb' : S.mkQ b = 0 := (injective_iff_map_eq_zero _).mp
    (injective_one_tmul_primeLocalCompletion A p _ hM) _ h0
  exact (Submodule.Quotient.mk_eq_zero S).mp hb'

/-- An element annihilating the finite extension quotient and avoiding any specified
finite family of primes away from its support. In particular it acts as a conductor. -/
theorem exists_conductor_avoiding_primes [Module.Finite A B] (p : PrimeSpectrum A)
    (hM : Module.support A (finiteExtensionQuotient A B) ⊆ {p})
    {ι : Type w} [Finite ι] (q : ι → PrimeSpectrum A) (hq : ∀ i, q i ≠ p) :
    ∃ a : A, (∀ i, a ∉ (q i).asIdeal) ∧
      ∀ b : B, ∃ d : A, algebraMap A B d = algebraMap A B a * b := by
  classical
  let I := Module.annihilator A (finiteExtensionQuotient A B)
  let F := Set.range (fun i ↦ (q i).asIdeal)
  have hfinite : F.Finite := Set.finite_range _
  have havoid : ¬ (I : Set A) ⊆ ⋃ J ∈ F, (J : Set A) := by
    intro h
    obtain ⟨J, hJF, hIJ⟩ := (Ideal.subset_union_prime_finite hfinite ⊥ ⊥
      (f := id) (by rintro _ ⟨i, rfl⟩ _ _; exact (q i).isPrime)).mp h
    obtain ⟨i, rfl⟩ := hJF
    exact hq i (hM (Module.mem_support_iff_of_finite.mpr hIJ))
  obtain ⟨a, ha, hnot⟩ := Set.not_subset.mp havoid
  refine ⟨a, fun i h ↦ hnot (Set.mem_iUnion₂.mpr ⟨_, ⟨i, rfl⟩, h⟩), fun b ↦ ?_⟩
  let S := (Algebra.linearMap A B).range
  have hb : a • S.mkQ b = 0 := Module.mem_annihilator.mp ha _
  rw [← map_smul, Algebra.smul_def] at hb
  exact (Submodule.Quotient.mk_eq_zero S).mp hb

end Langlands.AlgebraicGeometry
