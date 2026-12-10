import Langlands.Algebra.BilinFormPolynomialLaplacian
import Langlands.Algebra.LinearFormPolynomial

/-! # Harmonicity of the polynomial product of reflection hyperplanes -/

open Function Module MvPolynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {K E ι τ : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [Fintype ι] [DecidableEq ι] [Fintype τ]

local notation "Poly" => MvPolynomial ι K

/-- The product of the linear forms defining a finite family of hyperplanes,
written in basis coordinates. -/
noncomputable def hyperplaneProductPolynomial (b : Basis ι K E) (l : τ → E →ₗ[K] K) : Poly :=
  ∏ i, linearFormPolynomial b (l i)

omit [CharZero K] [Fintype τ] in
private theorem pairwise_not_associated_hyperplaneForms (b : Basis ι K E)
    {l : τ → E →ₗ[K] K} (hDistinct : Pairwise fun i j ↦ ∀ a : K, l j ≠ a • l i) :
    Pairwise fun i j ↦ ¬ Associated (linearFormPolynomial b (l i)) (linearFormPolynomial b (l j)) := by
  intro i j hij h
  obtain ⟨a, ha⟩ := linearFormPolynomial_eq_smul_of_associated b h
  exact hDistinct hij a ha

omit [CharZero K] in
/-- A reflection that permutes the given hyperplanes sends their product to
its negative. The defining equation of the reflecting hyperplane occurs once. -/
theorem linearPolynomialPullback_hyperplaneProduct_eq_neg
    (b : Basis ι K E) (l : τ → E →ₗ[K] K) (i : τ)
    (hne : ∀ j, l j ≠ 0)
    (hDistinct : Pairwise fun i j ↦ ∀ a : K, l j ≠ a • l i)
    (u : E) (hu : l i u = 2)
    (e : Equiv.Perm τ) (a : τ → K)
    (hperm : ∀ j, (l j).comp (LinearMap.id - (l i).smulRight u) = a j • l (e j)) :
    linearPolynomialPullback b (LinearMap.id - (l i).smulRight u)
      (hyperplaneProductPolynomial b l) = -hyperplaneProductPolynomial b l := by
  classical
  let r := linearPolynomialPullback b (LinearMap.id - (l i).smulRight u)
  let f (j : τ) := linearFormPolynomial b (l j)
  let p := hyperplaneProductPolynomial b l
  let c := ∏ j, a j
  have hrp : r p = C c * p := by
    change linearPolynomialPullback b (LinearMap.id - (l i).smulRight u) (∏ j, f j) =
      C (∏ j, a j) * ∏ j, f j
    rw [map_prod]
    simp_rw [f, linearPolynomialPullback_linearFormPolynomial, hperm, map_smul, smul_eq_C_mul]
    rw [Finset.prod_mul_distrib, ← map_prod,
      Equiv.prod_comp e (fun j ↦ linearFormPolynomial b (l j))]
  have hri : r (f i) = -f i := by
    have hcomp : (l i).comp (LinearMap.id - (l i).smulRight u) = -(l i) := by
      ext x
      simp [hu]
      ring
    change linearPolynomialPullback b (LinearMap.id - (l i).smulRight u)
      (linearFormPolynomial b (l i)) = -linearFormPolynomial b (l i)
    rw [linearPolynomialPullback_linearFormPolynomial, hcomp, map_neg]
  let p₀ := ∏ j ∈ Finset.univ.erase i, f j
  have hp : p = f i * p₀ := (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  have hirr (j : τ) : Irreducible (f j) := irreducible_linearFormPolynomial b (hne j)
  have hr₀ : r p₀ = -(C c) * p₀ := by
    apply mul_left_cancel₀ (hirr i).ne_zero
    have h := hrp
    rw [hp, map_mul, hri] at h
    calc
      _ = -(-f i * r p₀) := by rw [neg_mul, neg_neg]
      _ = -(C c * (f i * p₀)) := congrArg Neg.neg h
      _ = _ := by ring
  have hRel : IsRelPrime (f i) p₀ :=
    IsRelPrime.prod_right fun j hj ↦
      (hirr i).isRelPrime_iff_not_dvd.mpr fun hd ↦
        pairwise_not_associated_hyperplaneForms b hDistinct (Finset.mem_erase.mp hj).1.symm
          ((hirr i).associated_of_dvd (hirr j) hd)
  let I := Ideal.span {f i}
  let q := Ideal.Quotient.mkₐ K I
  have hq : q.comp r = q := by
    apply MvPolynomial.algHom_ext
    intro j
    change q (r (X j)) = q (X j)
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      show I = Ideal.span {f i} from rfl, Ideal.mem_span_singleton]
    exact linearFormPolynomial_dvd_linearPolynomialPullback_X_sub b (l i) u j
  have hq₀ : q p₀ ≠ 0 := by
    intro h
    have hd : f i ∣ p₀ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact (hirr i).not_isUnit (hRel dvd_rfl hd)
  have h := DFunLike.congr_fun hq p₀
  change q (r p₀) = q p₀ at h
  rw [hr₀, map_mul, map_neg] at h
  have hc : (-c - 1 : K) • q p₀ = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero, ← map_smul q (-c) p₀,
      smul_eq_C_mul, map_mul, map_neg]
    exact h
  have hc' : c = -1 :=
    (neg_neg c).symm.trans (congrArg Neg.neg (sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hq₀)))
  change r p = -p
  rw [hrp, hc', map_neg, map_one, neg_one_mul]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A finite family of distinct hyperplanes stable under its form-preserving
reflections has a harmonic defining product. -/
theorem bilinFormPolynomialLaplacian_hyperplaneProduct_eq_zero
    (coord : Basis ι K E) (B : LinearMap.BilinForm K E) (hB : B.Nondegenerate)
    (b : Basis κ K E) (l : τ → E →ₗ[K] K) (u : τ → E) (A : τ → B.IsometryEquiv B)
    (hne : ∀ i, l i ≠ 0) (hDistinct : Pairwise fun i j ↦ ∀ a : K, l j ≠ a • l i)
    (hu : ∀ i, l i (u i) = 2)
    (hA : ∀ i, (A i).toLinearEquiv.toLinearMap = LinearMap.id - (l i).smulRight (u i))
    (hperm : ∀ i, ∃ (e : Equiv.Perm τ) (a : τ → K),
      ∀ j, (l j).comp (A i).toLinearEquiv.toLinearMap = a j • l (e j)) :
    bilinFormPolynomialLaplacian coord B hB b (hyperplaneProductPolynomial coord l) = 0 := by
  apply bilinFormPolynomialLaplacian_prod_eq_zero_of_isAlternating coord B hB b
    (fun i ↦ linearFormPolynomial coord (l i)) A
    (fun i ↦ isHomogeneous_linearFormPolynomial coord (l i))
    (fun i ↦ totalDegree_linearFormPolynomial coord (hne i))
    (pairwise_not_associated_hyperplaneForms coord hDistinct)
  · intro i j
    rw [hA i]
    exact linearFormPolynomial_dvd_linearPolynomialPullback_X_sub coord (l i) (u i) j
  · intro i
    obtain ⟨e, a, hea⟩ := hperm i
    change linearPolynomialPullback coord (A i).toLinearEquiv.toLinearMap
      (hyperplaneProductPolynomial coord l) = -hyperplaneProductPolynomial coord l
    rw [hA i]
    exact linearPolynomialPullback_hyperplaneProduct_eq_neg coord l i hne hDistinct
      (u i) (hu i) e a (fun j ↦ by rw [← hA i]; exact hea j)

end Langlands.Algebra
