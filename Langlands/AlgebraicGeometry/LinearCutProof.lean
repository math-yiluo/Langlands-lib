import Langlands.AlgebraicGeometry.JetLoci
import Langlands.AnthropicFLT.Theorems.Thm_Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType

/-! # Linear cuts in affine jet schemes -/

noncomputable section

open AlgebraicGeometry Module MvPolynomial
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat Classical

namespace Langlands.AffineJet

variable {k ι τ A : Type*} [Field k] [Fintype ι] [Fintype τ]

private theorem form_sum [DecidableEq ι] (a : (ι → k) →ₗ[k] k) (z : ι → k) :
    ∑ i, a (Pi.single i 1) * z i = a z := by
  conv => rhs; rw [pi_eq_sum_univ' z, map_sum]
  simp [mul_comm]

/-- Write a linear form as a homogeneous linear polynomial in the given coordinates. -/
private def form : ((ι → k) →ₗ[k] k) →ₗ[k] MvPolynomial ι k where
  toFun a := ∑ i, a (Pi.single i 1) • X i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

private theorem form_proj (i : ι) :
    form (LinearMap.proj i) = (X i : MvPolynomial ι k) := by
  simp [form, Pi.single_apply]

/-- Substitution along a linear map of coordinate spaces. -/
private def pull (f : (τ → k) →ₗ[k] (ι → k)) : MvPolynomial ι k →ₐ[k] MvPolynomial τ k :=
  aeval fun i => form ((LinearMap.proj i).comp f)

omit [Fintype ι] in
private theorem pull_X (f : (τ → k) →ₗ[k] (ι → k)) (i : ι) :
    pull f (X i) = form ((LinearMap.proj i).comp f) := aeval_X _ _

private theorem pull_form (f : (τ → k) →ₗ[k] (ι → k)) (a : (ι → k) →ₗ[k] k) :
    pull f (form a) = form (a.comp f) := by
  change pull f (∑ i, a (Pi.single i 1) • X i) = _
  rw [map_sum]
  simp_rw [map_smul, pull_X, ← map_smul, ← map_sum]
  congr 1
  apply LinearMap.ext
  intro z
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    LinearMap.proj_apply] using form_sum a (f z)

private theorem pull_surjective (f : (τ → k) →ₗ[k] (ι → k))
    (g : (ι → k) →ₗ[k] (τ → k)) (h : g.comp f = LinearMap.id) :
    Function.Surjective (pull f) := by
  have he : (pull f).comp (pull g) = AlgHom.id k (MvPolynomial τ k) := by
    ext j
    rw [AlgHom.comp_apply, pull_X, pull_form, LinearMap.comp_assoc, h,
      LinearMap.comp_id, form_proj, AlgHom.id_apply]
  exact fun p => ⟨pull g p, DFunLike.congr_fun he p⟩

/-- A projection fixing the common kernel acts as the identity modulo any ideal
containing all the equations. Hence that ideal contains the kernel of restriction. -/
private theorem ker_pull_le (a : A → (ι → k) →ₗ[k] k)
    (f : (τ → k) →ₗ[k] (ι → k)) (g : (ι → k) →ₗ[k] (τ → k))
    (h : g.comp f = LinearMap.id) (hf : (⨅ i, LinearMap.ker (a i)) ≤ LinearMap.range f)
    (I : Ideal (MvPolynomial ι k)) (ha : ∀ i, form (a i) ∈ I) :
    RingHom.ker (pull f).toRingHom ≤ I := by
  let Q := Ideal.Quotient.mkₐ k I
  have hs : Submodule.span k (Set.range a) ≤ LinearMap.ker (Q.toLinearMap.comp form) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha i)
  have he : Q.comp ((pull g).comp (pull f)) = Q := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, pull_X, pull_form, ← form_proj i]
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    apply hs
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    obtain ⟨z, rfl⟩ := hf hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      ← LinearMap.comp_apply g f, h, LinearMap.id_apply, LinearMap.comp_apply, sub_self]
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Q p = 0
  rw [← DFunLike.congr_fun he p, AlgHom.comp_apply, AlgHom.comp_apply,
    show pull f p = 0 from hp, map_zero, map_zero]

private theorem ker_height (F : MvPolynomial ι k →+* MvPolynomial τ k)
    (hF : Function.Surjective F) :
    (RingHom.ker F).height = ((Fintype.card ι - Fintype.card τ : ℕ) : ℕ∞) := by
  have : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
  have h := Ideal.height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType k (RingHom.ker F)
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := F) hF),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, zero_add, ← WithBot.coe_add, WithBot.coe_eq_coe,
    ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at h
  rw [ENat.natCast_sub, ← h]
  exact (ENat.addLECancellable_of_ne_top (ENat.natCast_ne_top _)).add_tsub_cancel_right.symm

/-- The equations have a least prime, obtained by restriction to their common kernel. -/
private theorem least_prime (a : A → (ι → k) →ₗ[k] k) :
    ∃ p : PrimeSpectrum (MvPolynomial ι k), (∀ i, form (a i) ∈ p.asIdeal) ∧
      (∀ q : PrimeSpectrum (MvPolynomial ι k), (∀ i, form (a i) ∈ q.asIdeal) →
        p.asIdeal ≤ q.asIdeal) ∧
      p.asIdeal.height = ((Fintype.card ι - finrank k
        (⨅ i, LinearMap.ker (a i) : Submodule k (ι → k)) : ℕ) : ℕ∞) := by
  let W := ⨅ i, LinearMap.ker (a i)
  let e := (finBasis k W).equivFun.symm
  let f := W.subtype.comp e.toLinearMap
  have hf : LinearMap.range f = W := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e), Submodule.range_subtype]
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp e.injective))
  refine ⟨⟨RingHom.ker (pull f).toRingHom, RingHom.ker_isPrime _⟩, ?_, ?_, ?_⟩
  · intro i
    change pull f (form (a i)) = 0
    have h : (a i).comp f = 0 := by
      rw [← LinearMap.range_le_ker_iff, hf]
      exact iInf_le _ i
    rw [pull_form, h, map_zero]
  · exact fun q hq => ker_pull_le a f g hg hf.ge q.asIdeal hq
  · simpa only [Fintype.card_fin] using ker_height (pull f).toRingHom (pull_surjective f g hg)

variable {J B K : Type*} [Fintype J] [Field K] {N : ℕ}

private theorem form_eq_linearPolynomial (a : (J × Fin N → k) →ₗ[k] k) :
    form a = linearPolynomial a := by
  simp [form, linearPolynomial, MvPolynomial.smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 3
  funext j
  simp [Pi.single_apply]

private theorem linearCut_point (a : A → (J × Fin N → k) →ₗ[k] k)
    (b : B → (J × Fin N → k) →ₗ[k] k) (φ : k →+* K) (z : J × Fin N → K) :
    point φ z ∈ linearCut a b ↔
      (∀ i, ∑ l, φ (a i (Pi.single l 1)) * z l = 0) ∧
      (∀ j, ∑ l, φ (b j (Pi.single l 1)) * z l ≠ 0) := by
  change ((∀ i, linearPolynomial (a i) ∈ RingHom.ker (eval₂Hom φ z)) ∧
    (∀ j, linearPolynomial (b j) ∉ RingHom.ker (eval₂Hom φ z))) ↔ _
  simp only [RingHom.mem_ker, linearPolynomial,
    map_sum, map_mul, eval₂Hom_C, eval₂Hom_X', ne_eq]

private theorem linearCut_locallyClosed [Finite B] (a : A → (J × Fin N → k) →ₗ[k] k)
    (b : B → (J × Fin N → k) →ₗ[k] k) : IsLocallyClosed (linearCut a b) := by
  let S : Set (PrimeSpectrum (MvPolynomial (J × Fin N) k)) := linearCut a b
  change IsLocallyClosed S
  let U (j : B) : Set (PrimeSpectrum (MvPolynomial (J × Fin N) k)) :=
    PrimeSpectrum.basicOpen (linearPolynomial (b j))
  refine ⟨⋂ j, U j, PrimeSpectrum.zeroLocus (Set.range fun i => linearPolynomial (a i)),
    isOpen_iInter_of_finite (fun j => PrimeSpectrum.isOpen_basicOpen),
    PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
  ext p
  rw [Set.mem_inter_iff, Set.mem_iInter, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]
  exact and_comm

private theorem codim_of_least_prime {R : Type*} [CommRing R]
    (S : Set (Spec (CommRingCat.of R))) (p : PrimeSpectrum R) (hp : p ∈ S)
    (h : ∀ q : PrimeSpectrum R, q ∈ S → p.asIdeal ≤ q.asIdeal) :
    IsIrreducible S ∧ schemeCodim S = p.asIdeal.height := by
  have hsp (q : PrimeSpectrum R) (hq : q ∈ S) : p ⤳ q :=
    (PrimeSpectrum.le_iff_specializes p q).mp (h q hq)
  refine ⟨⟨⟨p, hp⟩, ?_⟩, le_antisymm ?_ ?_⟩
  · rintro U V hU hV ⟨q, hq, hqU⟩ ⟨r, hr, hrV⟩
    exact ⟨p, hp, (hsp q hq).mem_open hU hqU, (hsp r hr).mem_open hV hrV⟩
  · exact (iInf₂_le p hp).trans_eq (idealHeight_eq_coheight (CommRingCat.of R) p).symm
  · exact le_iInf₂ fun q hq => (Ideal.height_mono (h q hq)).trans_eq
      (idealHeight_eq_coheight (CommRingCat.of R) q)

/-- A nonempty cut by homogeneous linear equations and finitely many linear
inequations is irreducible and has codimension the rank of the equations. -/
theorem linearCutStatement : LinearCutStatement := by
  intro k J A B _ _ _ N a b
  refine ⟨?_, fun _ _ φ z => linearCut_point a b φ z, linearCut_locallyClosed a b, ?_⟩
  · intro z
    simpa only [RingHom.id_apply, form_sum] using linearCut_point a b (RingHom.id k) z
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp, hmin, hht⟩ := least_prime a
    simp only [form_eq_linearPolynomial] at hp hmin
    have hle (r : PrimeSpectrum (MvPolynomial (J × Fin N) k)) (hr : r ∈ linearCut a b) :
        p.asIdeal ≤ r.asIdeal := hmin r hr.1
    have hmem : p ∈ linearCut a b :=
      ⟨hp, fun j hj => hq.2 j (hle q hq hj)⟩
    obtain ⟨hirr, hdim⟩ := codim_of_least_prime (R := MvPolynomial (J × Fin N) k)
      (linearCut a b) p hmem hle
    rw [Fintype.card_prod, Fintype.card_fin] at hht
    exact ⟨hirr, hdim.trans hht⟩

end Langlands.AffineJet
