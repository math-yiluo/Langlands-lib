import Langlands.LinearAlgebra.RegularMatrixCyclicStatement
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Regular square matrices are precisely the cyclic matrices -/

noncomputable section

open Polynomial Matrix Function

universe u

namespace Langlands

namespace RegularMatrixCyclic

variable {k : Type u} [Field k] {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) k

theorem commute_aeval_of_commute {A T : Mat} (h : Commute T A) (p : k[X]) :
    Commute T (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial d c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_right c T).mul_right (h.pow_right d)

theorem commute_of_mem_centralizer {A T : Mat}
    (hT : T ∈ Subalgebra.centralizer k ({A} : Set Mat)) : Commute T A :=
  ((Subalgebra.mem_centralizer_iff k).mp hT A (Set.mem_singleton A)).symm

theorem mem_centralizer_of_commute {A T : Mat} (h : Commute T A) :
    T ∈ Subalgebra.centralizer k ({A} : Set Mat) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ rfl
  exact h.eq.symm

/-! ### A cyclic matrix has a centralizer of dimension `n` -/

theorem finrank_centralizer_of_hasCyclicMatrixVector {A : Mat}
    (hA : HasCyclicMatrixVector A) :
    Module.finrank k (Subalgebra.centralizer k ({A} : Set Mat)) = n := by
  obtain ⟨v, hv⟩ := hA
  let ev : Subalgebra.centralizer k ({A} : Set Mat) →ₗ[k] (Fin n → k) :=
    { toFun := fun T => (T : Mat) *ᵥ v
      map_add' := fun S T => by simp [Matrix.add_mulVec]
      map_smul' := fun c T => by simp [Matrix.smul_mulVec] }
  have hbij : Function.Bijective ev := by
    constructor
    · intro S T hST
      change (S : Mat) *ᵥ v = (T : Mat) *ᵥ v at hST
      apply Subtype.ext
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨q, rfl⟩ := exists_aeval_mulVec_of_cyclicVectorMatrix A v hv x
      have hS := commute_aeval_of_commute (commute_of_mem_centralizer S.2) q
      have hT := commute_aeval_of_commute (commute_of_mem_centralizer T.2) q
      rw [mulVec_mulVec, mulVec_mulVec, hS.eq, hT.eq, ← mulVec_mulVec, ← mulVec_mulVec, hST]
    · intro w
      obtain ⟨p, hp⟩ := exists_aeval_mulVec_of_cyclicVectorMatrix A v hv w
      exact ⟨⟨aeval A p, mem_centralizer_of_commute
        (commute_aeval_of_commute (Commute.refl A) p).symm⟩, hp⟩
  rw [(LinearEquiv.ofBijective ev hbij).finrank_eq, Module.finrank_fin_fun]

/-! ### A vector generating `k^n` over `k[A]` is cyclic -/

theorem cyclicVectorMatrix_mulVec (A : Mat) (v c : Fin n → k) :
    cyclicVectorMatrix A v *ᵥ c = ∑ j, c j • (A ^ (j : ℕ) *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, cyclicVectorMatrix, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem hasCyclicMatrixVector_of_forall_aeval {A : Mat} (v : Fin n → k)
    (h : ∀ w, ∃ p : k[X], aeval A p *ᵥ v = w) : HasCyclicMatrixVector A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨v, by simp [Matrix.det_fin_zero]⟩
  refine ⟨v, ?_⟩
  have hmon : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hne : A.charpoly ≠ 1 := by
    intro h1
    rw [h1, natDegree_one] at hdeg
    omega
  have hsurj : Function.Surjective (cyclicVectorMatrix A v).mulVec := by
    intro w
    obtain ⟨p, rfl⟩ := h w
    set q := p %ₘ A.charpoly with hq_def
    have hq : aeval A p = aeval A q := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div p A.charpoly]
      rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero]
    have hqdeg : q.natDegree < n := hdeg ▸ Polynomial.natDegree_modByMonic_lt p hmon hne
    refine ⟨fun j => q.coeff j, ?_⟩
    rw [hq, cyclicVectorMatrix_mulVec]
    conv_rhs => rw [Polynomial.as_sum_range' q n hqdeg]
    simp only [map_sum, aeval_monomial, ← Algebra.smul_def, sum_mulVec, smul_mulVec]
    exact (Finset.sum_range fun j => q.coeff j • (A ^ j *ᵥ v)).symm
  have hu : IsUnit (cyclicVectorMatrix A v) := mulVec_surjective_iff_isUnit.mp hsurj
  exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero

/-! ### The primary decomposition of `k^n` as a `k[X]`-module -/

theorem toLin'_aeval_apply (A : Mat) (q : k[X]) (x : Fin n → k) :
    aeval (Matrix.toLin' A) q x = aeval A q *ᵥ x := by
  have h := Polynomial.aeval_algHom_apply
    (Matrix.toLinAlgEquiv' : Mat ≃ₐ[k] Module.End k (Fin n → k)).toAlgHom A q
  have h' : aeval (Matrix.toLin' A) q = Matrix.toLin' (aeval A q) := h
  rw [h', Matrix.toLin'_apply]

theorem exists_primary_decomposition (A : Mat) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : ι → k[X]) (_ : ∀ i, Irreducible (p i)) (e : ι → ℕ)
      (t : (Fin n → k) ≃ₗ[k] (∀ i, k[X] ⧸ Ideal.span {p i ^ e i})),
      ∀ (q : k[X]) (x : Fin n → k), t (aeval A q *ᵥ x) = q • t x := by
  have hT : Module.IsTorsion k[X] (Module.AEval' (Matrix.toLin' A)) :=
    Module.AEval.isTorsion_of_finiteDimensional k (Fin n → k) (Matrix.toLin' A)
  obtain ⟨ι, hι, p, hp, e, ⟨s⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  let s' := s.trans (DirectSum.linearEquivFunOnFintype k[X] ι _)
  refine ⟨ι, hι, p, hp, e, (Module.AEval'.of (Matrix.toLin' A)).trans (s'.restrictScalars k), ?_⟩
  intro q x
  simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
  rw [← map_smul s', ← toLin'_aeval_apply, ← Module.End.smul_def, Module.AEval'.of,
    Module.AEval.of_aeval_smul]

/-! ### Pairwise coprime primary parts give a cyclic vector -/

theorem hasCyclicMatrixVector_of_equiv_pi_quotient {A : Mat} {ι : Type*} [Fintype ι]
    (I : ι → Ideal k[X]) (hI : Pairwise (IsCoprime on I))
    (t : (Fin n → k) ≃ₗ[k] (∀ i, k[X] ⧸ I i))
    (ht : ∀ (q : k[X]) (x : Fin n → k), t (aeval A q *ᵥ x) = q • t x) :
    HasCyclicMatrixVector A := by
  refine hasCyclicMatrixVector_of_forall_aeval (t.symm 1) fun w => ?_
  obtain ⟨y, hy⟩ := Ideal.quotientInfToPiQuotient_surj hI (t w)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨q, t.injective ?_⟩
  rw [ht, LinearEquiv.apply_symm_apply, ← hy]
  ext i
  simp only [Ideal.quotientInfToPiQuotient_mk, Pi.smul_apply, Pi.one_apply]
  change q • (Submodule.Quotient.mk 1 : k[X] ⧸ I i) = Submodule.Quotient.mk q
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

/-! ### Two primary parts for the same prime enlarge the centralizer -/

theorem exists_linearMap_quotient_ne_zero {p q : k[X]} (hq : Irreducible q) (hpq : q ∣ p)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ g : (k[X] ⧸ Ideal.span {p ^ a}) →ₗ[k[X]] (k[X] ⧸ Ideal.span {q ^ b}), g 1 ≠ 0 := by
  let c := q ^ (b - 1)
  have hb' : q ^ b = q * c := by
    rw [← pow_succ']
    congr 1
    omega
  have hle : Ideal.span {p ^ a} ≤
      LinearMap.ker ((Ideal.span {q ^ b}).mkQ ∘ₗ LinearMap.mulRight k[X] c) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mulRight_apply, Ideal.mem_span_singleton, hb']
    exact mul_dvd_mul (dvd_pow hpq ha) dvd_rfl
  refine ⟨(Ideal.span {p ^ a}).liftQ _ hle, ?_⟩
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {p ^ a})), ← Ideal.Quotient.mk_eq_mk,
    Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul,
    Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  change ¬q ^ b ∣ q ^ (b - 1)
  rw [pow_dvd_pow_iff hq.ne_zero hq.not_isUnit]
  omega

/-- Transport of a `k`-linear endomorphism of `D` to a matrix along `t`. -/
def matOf {D : Type*} [AddCommGroup D] [Module k D] (t : (Fin n → k) ≃ₗ[k] D)
    (S : D →ₗ[k] D) : Mat :=
  LinearMap.toMatrix' (t.symm.toLinearMap ∘ₗ S ∘ₗ t.toLinearMap)

theorem commute_matOf {A : Mat} {D : Type*} [AddCommGroup D] [Module k D] [SMul k[X] D]
    (t : (Fin n → k) ≃ₗ[k] D) (ht : ∀ x, t (A *ᵥ x) = (X : k[X]) • t x)
    (S : D →ₗ[k] D) (hS : ∀ m, S ((X : k[X]) • m) = (X : k[X]) • S m) :
    Commute (matOf t S) A := by
  have hsymm : ∀ z, t.symm ((X : k[X]) • z) = A *ᵥ t.symm z := by
    intro z
    apply t.injective
    rw [ht, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change _ * A = A * _
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, matOf, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun y => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply]
  rw [ht, hS, hsymm]

theorem lt_finrank_centralizer_of_equiv_pi_quotient {A : Mat} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (I : ι → Ideal k[X]) (t : (Fin n → k) ≃ₗ[k] (∀ i, k[X] ⧸ I i))
    (ht : ∀ x : Fin n → k, t (A *ᵥ x) = (X : k[X]) • t x)
    {i j : ι} (hij : i ≠ j) (g : (k[X] ⧸ I i) →ₗ[k[X]] (k[X] ⧸ I j)) (hg : g 1 ≠ 0) :
    n < Module.finrank k (Subalgebra.centralizer k ({A} : Set Mat)) := by
  have : FiniteDimensional k (∀ i, k[X] ⧸ I i) := t.finiteDimensional
  let F : (∀ i, k[X] ⧸ I i) →ₗ[k[X]] (∀ i, k[X] ⧸ I i) :=
    LinearMap.single k[X] (fun i => k[X] ⧸ I i) j ∘ₗ g ∘ₗ LinearMap.proj i
  let Φ : (∀ i, k[X] ⧸ I i) →ₗ[k] Mat :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ (LinearEquiv.conj t.symm).toLinearMap ∘ₗ
      LinearMap.mul k (∀ i, k[X] ⧸ I i)
  have hΦ : ∀ d, Φ d = matOf t (LinearMap.mul k (∀ i, k[X] ⧸ I i) d) := fun d => rfl
  have hΦinj : Function.Injective Φ := by
    intro d d' h
    rw [hΦ, hΦ] at h
    have h' := LinearMap.congr_fun (LinearMap.toMatrix'.injective h) (t.symm 1)
    simpa using h'
  have hFnot : matOf t (F.restrictScalars k) ∉ LinearMap.range Φ := by
    rintro ⟨d, hd⟩
    rw [hΦ] at hd
    have h' := LinearMap.congr_fun (LinearMap.toMatrix'.injective hd) (t.symm (Pi.single i 1))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.mul_apply', LinearMap.restrictScalars_apply, EmbeddingLike.apply_eq_iff_eq] at h'
    have h3 := congrFun h' j
    simp [F, Pi.single_eq_of_ne hij.symm] at h3
    exact hg h3.symm
  have hle : LinearMap.range Φ ≤ Subalgebra.toSubmodule
      (Subalgebra.centralizer k ({A} : Set Mat)) := by
    rintro _ ⟨d, rfl⟩
    rw [hΦ]
    exact mem_centralizer_of_commute (commute_matOf t ht _
      fun m => (LinearMap.mulLeft k[X] d).map_smul X m)
  have hFmem : matOf t (F.restrictScalars k) ∈ Subalgebra.toSubmodule
      (Subalgebra.centralizer k ({A} : Set Mat)) :=
    mem_centralizer_of_commute (commute_matOf t ht _ fun m => F.map_smul X m)
  have hlt : LinearMap.range Φ < Subalgebra.toSubmodule
      (Subalgebra.centralizer k ({A} : Set Mat)) :=
    lt_of_le_of_ne hle fun h => hFnot (h ▸ hFmem)
  have hfr := Submodule.finrank_lt_finrank_of_lt hlt
  rwa [LinearMap.finrank_range_of_inj hΦinj, ← t.finrank_eq, Module.finrank_fin_fun,
    Subalgebra.finrank_toSubmodule] at hfr

/-! ### Regular matrices are cyclic -/

theorem hasCyclicMatrixVector_of_finrank_centralizer {A : Mat}
    (hA : Module.finrank k (Subalgebra.centralizer k ({A} : Set Mat)) = n) :
    HasCyclicMatrixVector A := by
  classical
  obtain ⟨ι, hι, p, hp, e, t, ht⟩ := exists_primary_decomposition A
  by_cases hcop : Pairwise (IsCoprime on fun i => Ideal.span {p i ^ e i})
  · exact hasCyclicMatrixVector_of_equiv_pi_quotient _ hcop t ht
  · exfalso
    simp only [Pairwise, Function.onFun, not_forall] at hcop
    obtain ⟨i, j, hij, hnc⟩ := hcop
    rw [Ideal.isCoprime_span_singleton_iff] at hnc
    have hei : e i ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hnc
      exact hnc isCoprime_one_left
    have hej : e j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hnc
      exact hnc isCoprime_one_right
    have hdvd : p j ∣ p i := by
      by_contra hnd
      exact hnc ((hp j).coprime_iff_not_dvd.mpr hnd).symm.pow
    obtain ⟨g, hg⟩ := exists_linearMap_quotient_ne_zero (hp j) hdvd hei hej
    have hlt := lt_finrank_centralizer_of_equiv_pi_quotient _ t
      (fun x => by simpa using ht X x) hij g hg
    omega

end RegularMatrixCyclic

open RegularMatrixCyclic in
/-- Over any field, an `n` by `n` matrix has centralizer dimension `n` iff it has a cyclic vector. -/
theorem regularMatrixCyclic : RegularMatrixCyclicStatement.{u} := by
  intro k _ n A
  exact ⟨hasCyclicMatrixVector_of_finrank_centralizer,
    finrank_centralizer_of_hasCyclicMatrixVector⟩

end Langlands
