import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Ring.GeomSum
import Langlands.CommutativeAlgebra.SeparableNoetherNormalization

/-! # Noether normalizations with prescribed linear parts

Let `B` be integral over `k[z_1, …, z_r]` for elements `z_i ∈ B`. For arbitrary elements
`ℓ_i ∈ B`, constants `c_i ∈ k` and every large enough exponent `K`, the algebra `B` is also
integral over `k[p_1, …, p_r]` with `p_i = ℓ_i + (z_i - c_i)^K`. This is the classical
substitution trick from the proof of Noether normalization, used here to make the
normalization agree to first order at the point `z = c` with the given elements `ℓ_i`.

Combined with `exists_separable_equations`, which extracts from an integral normalization of a
domain monic equations of generators with simple roots off a hypersurface, this gives
normalizations adapted to a point.

## Main results

- `isIntegral_of_pow_eq_aeval`: elements whose `N_i`-th powers are values of polynomials of
  total degree `< N_i` are integral.
- `isIntegral_aeval_add_sub_pow`: the substitution trick.
- `exists_separable_equations`: monic separable equations for an integral normalization of a
  domain.
-/

namespace Langlands.CommutativeAlgebra

section Reduction

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- **Reduced monomials.** Let `w : κ → B` with `κ` finite. If every `w i ^ N i` is the value at
`w` of a polynomial of total degree less than `N i`, then every `w i` is integral. -/
theorem isIntegral_of_pow_eq_aeval {κ : Type*} [Fintype κ] (w : κ → B) (N : κ → ℕ)
    (h : ∀ i, ∃ q : MvPolynomial κ R, q.totalDegree < N i ∧ MvPolynomial.aeval w q = w i ^ N i)
    (i : κ) : IsIntegral R (w i) := by
  classical
  choose q hqdeg hq using h
  set G : Submodule R B := (MvPolynomial.restrictDegree κ R (∑ j, N j)).map
    (MvPolynomial.aeval w : MvPolynomial κ R →ₐ[R] B).toLinearMap with hG
  have key : ∀ D, ∀ f : MvPolynomial κ R, f.totalDegree ≤ D → MvPolynomial.aeval w f ∈ G := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
    intro f hf
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    have hαD : Finsupp.degree α ≤ D := (MvPolynomial.le_totalDegree hα).trans hf
    have hmon : MvPolynomial.monomial α (f.coeff α) =
        f.coeff α • MvPolynomial.monomial α (1 : R) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hred : ∀ j, α j < N j
    · refine ⟨MvPolynomial.monomial α 1, (MvPolynomial.mem_restrictDegree _ _ _).mpr ?_, rfl⟩
      intro β hβ j
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]
      exact (hred j).le.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    · push Not at hred
      obtain ⟨j, hj⟩ := hred
      have hjN : Finsupp.single j (N j) ≤ α := Finsupp.single_le_iff.mpr hj
      set β := α - Finsupp.single j (N j) with hβ_def
      have hαβ : α = β + Finsupp.single j (N j) := (tsub_add_cancel_of_le hjN).symm
      have hdeg : Finsupp.degree β + N j = Finsupp.degree α := by
        rw [hαβ, map_add, Finsupp.degree_single]
      have hval : MvPolynomial.aeval w (MvPolynomial.monomial α (1 : R)) =
          MvPolynomial.aeval w (MvPolynomial.monomial β 1 * q j) := by
        have hsplit : MvPolynomial.monomial (β + Finsupp.single j (N j)) (1 : R) =
            MvPolynomial.monomial β 1 * MvPolynomial.X j ^ N j := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [map_mul, hq j, hαβ, hsplit, map_mul, map_pow, MvPolynomial.aeval_X]
      rw [hval]
      have hlt : (MvPolynomial.monomial β (1 : R) * q j).totalDegree < D := by
        calc (MvPolynomial.monomial β (1 : R) * q j).totalDegree
            ≤ (MvPolynomial.monomial β (1 : R)).totalDegree + (q j).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ < Finsupp.degree β + N j :=
              add_lt_add_of_le_of_lt (MvPolynomial.totalDegree_monomial_le _ _) (hqdeg j)
          _ ≤ D := hdeg ▸ hαD
      exact ih _ hlt _ le_rfl
  have hFG : (MvPolynomial.aeval w : MvPolynomial κ R →ₐ[R] B).range.toSubmodule.FG := by
    have heq : (MvPolynomial.aeval w : MvPolynomial κ R →ₐ[R] B).range.toSubmodule = G := by
      apply le_antisymm
      · intro x hx
        rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range] at hx
        obtain ⟨f, rfl⟩ := hx
        exact key _ f le_rfl
      · intro x hx
        obtain ⟨f, -, rfl⟩ := Submodule.mem_map.mp hx
        exact (Subalgebra.mem_toSubmodule _).mpr ((AlgHom.mem_range _).mpr ⟨f, rfl⟩)
    rw [heq]
    exact (Module.Finite.iff_fg.mp inferInstance).map _
  exact IsIntegral.of_mem_of_fg _ hFG (w i)
    ((AlgHom.mem_range _).mpr ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩)

end Reduction

/-- An element integral along `φ` satisfies a monic relation of positive degree. -/
theorem exists_pow_add_sum_eq_zero {R B : Type*} [CommRing R] [CommRing B] (φ : R →+* B)
    {x : B} (hx : φ.IsIntegralElem x) :
    ∃ (e : ℕ) (a : ℕ → R), 0 < e ∧ x ^ e + ∑ j ∈ Finset.range e, φ (a j) * x ^ j = 0 := by
  obtain ⟨f, hf, hfx⟩ := hx
  refine ⟨f.natDegree + 1, fun j => if j = 0 then 0 else f.coeff (j - 1), Nat.succ_pos _, ?_⟩
  rw [hf.as_sum] at hfx
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hfx
  rw [Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, ↓reduceIte, add_tsub_cancel_right, map_zero, zero_mul,
    add_zero]
  have hsum : ∑ j ∈ Finset.range f.natDegree, φ (f.coeff j) * x ^ (j + 1) =
      x * ∑ j ∈ Finset.range f.natDegree, φ (f.coeff j) * x ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  linear_combination x * hfx

/-- Total degree does not grow under substitution of polynomials of total degree at most one. -/
theorem totalDegree_aeval_le {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {κ σ : Type*} (Z : κ → MvPolynomial σ S) (hZ : ∀ j, (Z j).totalDegree ≤ 1)
    (a : MvPolynomial κ k) : (MvPolynomial.aeval Z a).totalDegree ≤ a.totalDegree := by
  classical
  conv_lhs => rw [a.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun α hα => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hα)
  refine Finset.sum_le_sum fun j _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc α j * (Z j).totalDegree ≤ α j * 1 := Nat.mul_le_mul_left _ (hZ j)
    _ = α j := mul_one _

section Substitution

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- One step of the substitution trick. Let `B` be an algebra over `R = k[X_κ]` on which `X_i`
acts as `ℓ + w_i^K` and the constants act through `k`. Suppose
`ℓ^e + ∑_{j<e} a_j(z) ℓ^j = 0`, where `z_j = w_j + c_j`, `e > 0` and every `a_j` has total
degree `< K`. Then `w_i^{K e}` is the value at `w` of a polynomial over `R` of total degree
`< K e`. -/
theorem exists_totalDegree_lt_of_relation {κ : Type*} [Algebra (MvPolynomial κ k) B]
    (w : κ → B) (c : κ → k) (i : κ) (ℓ : B) (K : ℕ)
    (hX : algebraMap (MvPolynomial κ k) B (MvPolynomial.X i) = ℓ + w i ^ K)
    (hC : ∀ a : k, algebraMap (MvPolynomial κ k) B (MvPolynomial.C a) = algebraMap k B a)
    {e : ℕ} (he : 0 < e) (a : ℕ → MvPolynomial κ k)
    (hrel : ℓ ^ e + ∑ j ∈ Finset.range e,
      MvPolynomial.aeval (fun j => w j + algebraMap k B (c j)) (a j) * ℓ ^ j = 0)
    (hdeg : ∀ j ∈ Finset.range e, (a j).totalDegree < K) :
    ∃ q : MvPolynomial κ (MvPolynomial κ k), q.totalDegree < K * e ∧
      MvPolynomial.aeval w q = w i ^ (K * e) := by
  classical
  -- the substituted coordinates `Z_j = W_j + c_j`
  let Z : κ → MvPolynomial κ (MvPolynomial κ k) := fun j =>
    MvPolynomial.X j + MvPolynomial.C (MvPolynomial.C (c j))
  have hZdeg : ∀ j, (Z j).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
  have hZval : ∀ g : MvPolynomial κ k, MvPolynomial.aeval w (MvPolynomial.aeval Z g) =
      MvPolynomial.aeval (fun j => w j + algebraMap k B (c j)) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
        hC]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f j hf =>
      rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_add,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, hC]
  -- the substituted element `Λ = X_i - W_i^K`
  let Λ : MvPolynomial κ (MvPolynomial κ k) := MvPolynomial.C (MvPolynomial.X i) - MvPolynomial.X i ^ K
  have hΛval : MvPolynomial.aeval w Λ = ℓ := by
    simp only [Λ, map_sub, MvPolynomial.aeval_C, hX, map_pow, MvPolynomial.aeval_X]
    ring
  have hXK : (MvPolynomial.X i ^ K : MvPolynomial κ (MvPolynomial κ k)).totalDegree ≤ K := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hΛdeg : Λ.totalDegree ≤ K := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hXK)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  have hnegdeg : (-MvPolynomial.X i ^ K : MvPolynomial κ (MvPolynomial κ k)).totalDegree ≤ K := by
    rw [MvPolynomial.totalDegree_neg]
    exact hXK
  have hpow : ∀ (f : MvPolynomial κ (MvPolynomial κ k)) (n : ℕ), f.totalDegree ≤ K → (f ^ n).totalDegree ≤ K * n :=
    fun f n hf => (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
  -- the polynomial `Ψ = Φ - (-W_i^K)^e`, where `Φ` is the relation evaluated at `Λ`
  set Ψ : MvPolynomial κ (MvPolynomial κ k) := (Λ ^ e - (-MvPolynomial.X i ^ K) ^ e) +
    ∑ j ∈ Finset.range e, MvPolynomial.aeval Z (a j) * Λ ^ j with hΨ_def
  have hΨval : MvPolynomial.aeval w Ψ = -(-w i ^ K) ^ e := by
    have : MvPolynomial.aeval w Ψ = (ℓ ^ e + ∑ j ∈ Finset.range e,
        MvPolynomial.aeval (fun j => w j + algebraMap k B (c j)) (a j) * ℓ ^ j) -
        (-w i ^ K) ^ e := by
      simp only [Ψ, map_add, map_sub, map_pow, map_neg, map_sum, map_mul, hΛval, hZval,
        MvPolynomial.aeval_X]
      ring
    rw [this, hrel, zero_sub]
  have hΨdeg : Ψ.totalDegree < K * e := by
    have hD : ∀ j ∈ Finset.range e, (a j).totalDegree + K * (e - 1) < K * e := by
      intro j hj
      have h1 := hdeg j hj
      have h2 : K * (e - 1) + K = K * e := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
      omega
    have hK : 0 < K := (Nat.zero_le _).trans_lt (hdeg 0 (Finset.mem_range.mpr he))
    refine (MvPolynomial.totalDegree_add _ _).trans_lt (max_lt ?_ ?_)
    · -- `Λ^e - (-W^K)^e = (∑ Λ^a (-W^K)^(e-1-a)) * C (X i)`
      rw [← geom_sum₂_mul]
      have hdiff : Λ - -MvPolynomial.X i ^ K = MvPolynomial.C (MvPolynomial.X i) := by
        simp only [Λ]
        ring
      rw [hdiff]
      refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
      rw [MvPolynomial.totalDegree_C, add_zero]
      refine (MvPolynomial.totalDegree_finsetSum_le fun b hb => ?_).trans_lt
        (show K * (e - 1) < K * e from Nat.mul_lt_mul_of_pos_left (by omega) hK)
      have hb' := Finset.mem_range.mp hb
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      calc (Λ ^ b).totalDegree + ((-MvPolynomial.X i ^ K) ^ (e - 1 - b)).totalDegree
          ≤ K * b + K * (e - 1 - b) := add_le_add (hpow _ _ hΛdeg) (hpow _ _ hnegdeg)
        _ = K * (e - 1) := by rw [← mul_add]; congr 1; omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (Nat.zero_lt_of_lt (Nat.mul_pos hK he))]
      intro j hj
      refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
      refine lt_of_le_of_lt (add_le_add (totalDegree_aeval_le Z hZdeg (a j))
        ((hpow _ j hΛdeg).trans (Nat.mul_le_mul_left _ ?_))) (hD j hj)
      exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine ⟨-(MvPolynomial.C ((-1 : MvPolynomial κ k) ^ e) * Ψ), ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_neg]
    refine (MvPolynomial.totalDegree_mul _ _).trans_lt ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hΨdeg
  · rw [map_neg, map_mul, hΨval, MvPolynomial.aeval_C, map_pow, map_neg, map_one, pow_mul]
    rw [neg_pow (w i ^ K), mul_neg, neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul]

/-- **The substitution trick.** Let `B` be integral over `k[z]` for `z : κ → B`, and let
`ℓ : κ → B` and `c : κ → k`. For all large `K`, `B` is integral over `k[p]` with
`p_i = ℓ_i + (z_i - c_i)^K`. -/
theorem isIntegral_aeval_add_sub_pow {κ : Type*} [Fintype κ] (z ℓ : κ → B) (c : κ → k)
    (hz : (MvPolynomial.aeval z : MvPolynomial κ k →ₐ[k] B).IsIntegral) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      (MvPolynomial.aeval fun i => ℓ i + (z i - algebraMap k B (c i)) ^ K :
        MvPolynomial κ k →ₐ[k] B).IsIntegral := by
  classical
  have hrel := fun i => exists_pow_add_sum_eq_zero _ (hz (ℓ i))
  choose e a he hrel using hrel
  refine ⟨∑ i, ∑ j ∈ Finset.range (e i), (a i j).totalDegree + 1, fun K hK => ?_⟩
  set w : κ → B := fun i => z i - algebraMap k B (c i) with hw_def
  set p : κ → B := fun i => ℓ i + w i ^ K with hp_def
  let _ : Algebra (MvPolynomial κ k) B :=
    (MvPolynomial.aeval p : MvPolynomial κ k →ₐ[k] B).toRingHom.toAlgebra
  have hX : ∀ i, algebraMap (MvPolynomial κ k) B (MvPolynomial.X i) = ℓ i + w i ^ K := fun i =>
    MvPolynomial.aeval_X p i
  have hC : ∀ c' : k, algebraMap (MvPolynomial κ k) B (MvPolynomial.C c') = algebraMap k B c' :=
    fun c' => MvPolynomial.aeval_C p c'
  have hzw : ∀ j, z j = w j + algebraMap k B (c j) := fun j => by simp [w]
  have hzfun : z = fun j => w j + algebraMap k B (c j) := funext hzw
  -- each `w_i` is integral
  have hwint : ∀ i, IsIntegral (MvPolynomial κ k) (w i) := by
    refine isIntegral_of_pow_eq_aeval w (fun i => K * e i) fun i => ?_
    refine exists_totalDegree_lt_of_relation w c i (ℓ i) K (hX i) hC (he i) (a i) ?_ ?_
    · rw [← hzfun]
      exact hrel i
    · intro j hj
      have h1 : (a i j).totalDegree ≤ ∑ j ∈ Finset.range (e i), (a i j).totalDegree :=
        Finset.single_le_sum (f := fun j => (a i j).totalDegree) (fun _ _ => Nat.zero_le _) hj
      have h2 : ∑ j ∈ Finset.range (e i), (a i j).totalDegree ≤
          ∑ i, ∑ j ∈ Finset.range (e i), (a i j).totalDegree :=
        Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (e i), (a i j).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  -- hence so are the `z_j`, and every value of a polynomial in `z`
  have hzint : ∀ j, z j ∈ integralClosure (MvPolynomial κ k) B := by
    intro j
    rw [hzw j, ← hC]
    exact add_mem (hwint j) (Subalgebra.algebraMap_mem _ _)
  have hsub : ∀ g : MvPolynomial κ k,
      MvPolynomial.aeval z g ∈ integralClosure (MvPolynomial κ k) B := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a' =>
      rw [MvPolynomial.aeval_C, ← hC]
      exact Subalgebra.algebraMap_mem _ _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f j hf => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hf (hzint j)
  let φ : MvPolynomial κ k →+* integralClosure (MvPolynomial κ k) B :=
    (MvPolynomial.aeval z : MvPolynomial κ k →ₐ[k] B).toRingHom.codRestrict _ hsub
  intro b
  obtain ⟨f, hf, hfb⟩ := hz b
  have hb : IsIntegral (integralClosure (MvPolynomial κ k) B) b := by
    refine ⟨f.map φ, hf.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hfb
  exact isIntegral_trans b hb

end Substitution

section Separable

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]

/-- **Separable equations.** Let `g : k[X_κ] → B` be an integral `k`-algebra map into a
domain, `k` of characteristic zero, and `b : ι → B`. There are monic equations `μ j` over `k[X_κ]`
of the elements `b j` and a nonzero `δ ∈ k[X_κ]` such that, at every `c` with `δ(c) ≠ 0`, the
specialised equations `μ j (c)` have only simple roots. -/
theorem exists_separable_equations {κ ι : Type*} (g : MvPolynomial κ k →ₐ[k] B)
    (hgint : g.IsIntegral) (b : ι → B) [Fintype ι] :
    ∃ (μ : ι → Polynomial (MvPolynomial κ k)) (δ : MvPolynomial κ k),
      (∀ j, (μ j).Monic) ∧ (∀ j, ((μ j).map g.toRingHom).eval (b j) = 0) ∧ δ ≠ 0 ∧
      ∀ c : κ → k, MvPolynomial.eval c δ ≠ 0 → ∀ j t,
        ((μ j).map (MvPolynomial.eval c)).eval t = 0 →
          ((μ j).map (MvPolynomial.eval c)).derivative.eval t ≠ 0 := by
  classical
  let _ : Algebra (MvPolynomial κ k) B := g.toRingHom.toAlgebra
  have : CharZero (MvPolynomial κ k) :=
    charZero_of_injective_algebraMap (MvPolynomial.C_injective κ k)
  have hint : ∀ j, IsIntegral (MvPolynomial κ k) (b j) := fun j => hgint (b j)
  have hsep : ∀ j, ((minpoly (MvPolynomial κ k) (b j)).map
      (algebraMap (MvPolynomial κ k) (FractionRing (MvPolynomial κ k)))).Separable :=
    fun j => ((minpoly.monic (hint j)).irreducible_iff_irreducible_map_fraction_map.mp
      (minpoly.irreducible (hint j))).separable
  choose A' B' d hd hbez using fun j =>
    exists_mul_add_mul_derivative_eq_C (FractionRing (MvPolynomial κ k)) (hsep j)
  refine ⟨fun j => minpoly (MvPolynomial κ k) (b j), ∏ j, d j,
    fun j => minpoly.monic (hint j), fun j => ?_, ?_, ?_⟩
  · rw [Polynomial.eval_map]
    exact minpoly.aeval (MvPolynomial κ k) (b j)
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  · intro c hc j t ht h0
    have hcj : MvPolynomial.eval c (d j) ≠ 0 := by
      rw [map_prod] at hc
      exact (Finset.prod_ne_zero_iff.mp hc) j (Finset.mem_univ j)
    have h := congrArg (fun q => (q.map (MvPolynomial.eval c)).eval t) (hbez j)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C, ← Polynomial.derivative_map] at h
    rw [ht, h0, mul_zero, mul_zero, zero_add] at h
    exact hcj h.symm

end Separable

end Langlands.CommutativeAlgebra
