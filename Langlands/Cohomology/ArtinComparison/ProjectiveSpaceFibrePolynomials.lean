import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Multilinear.Pi
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-! # Polynomials of bounded degree on the fibres of projective space -/

open scoped BigOperators Nat

namespace Langlands.Cohomology.ArtinComparison.TwistFrames

section Growth

private theorem iteratedDeriv_zero_of_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {d n : ℕ} (hd : d < n) {C : ℝ}
    (hC : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ d) :
    iteratedDeriv n f 0 = 0 := by
  by_contra hne
  have hn : 0 < ‖iteratedDeriv n f 0‖ := norm_pos_iff.mpr hne
  let M : ℝ := n.factorial * C
  let R : ℝ := max 1 ((M + 1) / ‖iteratedDeriv n f 0‖)
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR₀
    (c := 0) (C := C * R ^ d) hf.diffContOnCl (by
      intro z hz
      have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      simpa only [hzR] using hC z (hzR.symm ▸ hR))
  have hscaled := (le_div_iff₀ (pow_pos hR₀ n)).mp hbound
  have hpow : R ^ d * R ≤ R ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hR hd
  have hle : ‖iteratedDeriv n f 0‖ * (R ^ d * R) ≤ M * R ^ d :=
    (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans (by
      simpa only [M, mul_assoc] using hscaled)
  have hle' : ‖iteratedDeriv n f 0‖ * R ≤ M := by
    apply (mul_le_mul_iff_right₀ (pow_pos hR₀ d)).mp
    convert hle using 1 <;> ring
  have hgt := (div_le_iff₀ hn).mp
    (le_max_right 1 ((M + 1) / ‖iteratedDeriv n f 0‖))
  change M + 1 ≤ R * ‖iteratedDeriv n f 0‖ at hgt
  rw [mul_comm] at hgt
  linarith

private noncomputable def diagonalPoly {ι : Type*} [Fintype ι] {n : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) :
    MvPolynomial ι ℂ := by
  classical
  exact ∑ a : Fin n → ι,
    MvPolynomial.C (L fun j => Pi.single (a j) 1) * ∏ j, MvPolynomial.X (a j)

private theorem eval_diagonalPoly {ι : Type*} [Fintype ι] {n : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) (x : ι → ℂ) :
    MvPolynomial.eval x (diagonalPoly L) = L fun _ => x := by
  classical
  have hx : (fun _ : Fin n => x) = fun _ => ∑ i, Pi.single i (x i) := by
    simp only [Finset.univ_sum_single]
  rw [hx]
  change _ = L.toMultilinearMap (fun _ => ∑ i, Pi.single i (x i))
  rw [MultilinearMap.map_sum]
  simp only [diagonalPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro a _
  have hsingle (j : Fin n) : Pi.single (a j) (x (a j)) = x (a j) • Pi.single (a j) 1 := by
    ext i
    by_cases hij : i = a j <;> simp [hij]
  simp only [hsingle, MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
  rfl

private theorem totalDegree_diagonalPoly_le {ι : Type*} [Fintype ι] {n : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => ι → ℂ) ℂ) :
    (diagonalPoly L).totalDegree ≤ n := by
  classical
  unfold diagonalPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (le_of_eq ?_)
  simp only [MvPolynomial.totalDegree_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- An entire function on `ℂ^ι` with `‖f x‖ ≤ C · max 1 ‖x‖ ^ d` is the evaluation of a
polynomial of total degree at most `d`. -/
theorem exists_mvPolynomial_totalDegree_le_of_growth {ι : Type*} [Fintype ι]
    {f : (ι → ℂ) → ℂ} (hf : ∀ x, AnalyticAt ℂ f x)
    {d : ℕ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C * max 1 ‖x‖ ^ d) :
    ∃ p : MvPolynomial ι ℂ, p.totalDegree ≤ d ∧ ∀ x, MvPolynomial.eval x p = f x := by
  obtain ⟨p, hp⟩ := hf 0
  refine ⟨∑ n ∈ Finset.range (d + 1), diagonalPoly (p n), ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    exact (totalDegree_diagonalPoly_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  let l := ContinuousLinearMap.toSpanSingleton ℂ x
  let g := f ∘ l
  have hg : Differentiable ℂ g := fun z =>
    ((hf (l z)).compContinuousLinearMap (u := l) (x := z)).differentiableAt
  have hgrowth (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ (C * max 1 ‖x‖ ^ d) * ‖z‖ ^ d := by
    have hmax : max 1 ‖l z‖ ≤ ‖z‖ * max 1 ‖x‖ := by
      apply max_le
      · exact hz.trans (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _))
      · rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
    have hC₀ : 0 ≤ C := by simpa using (norm_nonneg (f 0)).trans (hC 0)
    calc
      ‖g z‖ ≤ C * max 1 ‖l z‖ ^ d := hC _
      _ ≤ C * (‖z‖ * max 1 ‖x‖) ^ d := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have hseries : HasFPowerSeriesAt g (p.compContinuousLinearMap l) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := l) (by simpa [l] using hp)
  obtain ⟨r, hr⟩ := hseries
  have hcoeff (n : ℕ) : p n (fun _ => x) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 := by
    have hn := hr.factorial_smul (y := (1 : ℂ)) n
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simp only [FormalMultilinearSeries.compContinuousLinearMap,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, l,
      ContinuousLinearMap.toSpanSingleton_apply_one, nsmul_eq_mul] at hn
    rw [← hn, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]
  have ht := Complex.taylorSeries_eq_of_entire' 0 1 hg
  simp only [sub_zero, one_pow, mul_one] at ht
  rw [tsum_eq_sum (s := Finset.range (d + 1))] at ht
  · simpa only [map_sum, eval_diagonalPoly, hcoeff, g, Function.comp_apply, l,
      ContinuousLinearMap.toSpanSingleton_apply_one] using ht
  · intro n hn
    rw [iteratedDeriv_zero_of_growth hg (by simpa using hn) hgrowth, mul_zero]

end Growth

section Grid

/-- The grid point `(t₁, …, tₘ)` with integer entries `0 ≤ tⱼ ≤ D`. -/
def gridPoint {m D : ℕ} (t : Fin m → Fin (D + 1)) : Fin m → ℂ :=
  fun j => ((t j : ℕ) : ℂ)

/-- Each coefficient of a polynomial of total degree at most `D` in `m` variables is a fixed
linear combination of its values at the grid points `{0, …, D}ᵐ`. -/
theorem exists_coeff_eq_sum_eval_gridPoint (m D : ℕ) (β : Fin m →₀ ℕ) :
    ∃ c : (Fin m → Fin (D + 1)) → ℂ, ∀ p : MvPolynomial (Fin m) ℂ, p.totalDegree ≤ D →
      p.coeff β = ∑ t, c t * MvPolynomial.eval (gridPoint t) p := by
  classical
  let P := MvPolynomial.restrictTotalDegree (Fin m) ℂ D
  let E : P →ₗ[ℂ] ((Fin m → Fin (D + 1)) → ℂ) :=
    LinearMap.pi fun t => (MvPolynomial.aeval (gridPoint t)).toLinearMap ∘ₗ P.subtype
  have hE : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    let S : Fin m → Finset ℂ := fun _ => Finset.univ.image fun k : Fin (D + 1) => ((k : ℕ) : ℂ)
    have hS : ∀ j, (S j).card = D + 1 := by
      intro j
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h)),
        Finset.card_univ, Fintype.card_fin]
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p.1 S (fun j => ?_) (fun x hx => ?_)
    · rw [hS j]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree p.1 j).trans
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.2))
    · have hx' : ∀ j, ∃ k : Fin (D + 1), ((k : ℕ) : ℂ) = x j := by
        intro j
        simpa [S] using hx j
      choose t ht using hx'
      have h := congrFun hp t
      have hxt : x = gridPoint t := funext fun j => (ht j).symm
      rw [hxt]
      simpa [E, MvPolynomial.coe_aeval_eq_eval] using h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective E hE
  let lin : ((Fin m → Fin (D + 1)) → ℂ) →ₗ[ℂ] ℂ := (MvPolynomial.lcoeff ℂ β ∘ₗ P.subtype) ∘ₗ g
  refine ⟨fun t => lin (Pi.single t 1), fun p hp => ?_⟩
  let p' : P := ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp⟩
  have h1 : p.coeff β = lin (E p') := by
    change _ = MvPolynomial.lcoeff ℂ β ((g.comp E) p').1
    rw [hg]
    rfl
  rw [h1, LinearMap.pi_apply_eq_sum_univ lin (E p')]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_eq_mul, mul_comm]
  congr 1
  change lin _ = lin _
  congr 1
  funext j
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

end Grid

section Exponents

variable (n D : ℕ)

/-- The exponent vectors `α` of the monomials of degree `D` in `n + 1` variables. -/
abbrev FibreExponent : Type := ↥(Finset.Nat.antidiagonalTuple (n + 1) D)

variable {n D}

/-- The exponent `(α₁, …, αₙ)` of the dehomogenized monomial `X^α / X₀^D`. -/
noncomputable def tailExponent (α : FibreExponent n D) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.tail α.1)

theorem tailExponent_injective : Function.Injective (tailExponent (n := n) (D := D)) := by
  intro α α' h
  have ht : Fin.tail α.1 = Fin.tail α'.1 := by
    simpa [tailExponent] using congrArg Finsupp.equivFunOnFinite h
  have hα := (Finset.Nat.mem_antidiagonalTuple).mp α.2
  have hα' := (Finset.Nat.mem_antidiagonalTuple).mp α'.2
  rw [Fin.sum_univ_succ] at hα hα'
  have h0 : α.1 0 = α'.1 0 := by
    have : ∑ i : Fin n, α.1 i.succ = ∑ i : Fin n, α'.1 i.succ :=
      Finset.sum_congr rfl fun i _ => congrFun ht i
    omega
  apply Subtype.ext
  funext l
  refine Fin.cases h0 (fun i => congrFun ht i) l

theorem prod_insertNth_pow (α : FibreExponent n D) (z : Fin n → ℂ) :
    ∏ l, (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) l ^ α.1 l =
      ∏ j, z j ^ tailExponent α j := by
  rw [Fin.insertNth_zero', Fin.prod_univ_succ, Fin.cons_zero, one_pow, one_mul]
  rfl

theorem exists_tailExponent_eq {β : Fin n →₀ ℕ} (hβ : (β.sum fun _ e => e) ≤ D) :
    ∃ α : FibreExponent n D, tailExponent α = β := by
  refine ⟨⟨Fin.cons (D - β.sum fun _ e => e) β, ?_⟩, ?_⟩
  · rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← Finsupp.sum_fintype β (fun _ e => e) (fun _ => rfl)]
    omega
  · ext j
    simp [tailExponent]

/-- A polynomial of total degree at most `D` in `z₁, …, zₙ`, written as the dehomogenization
`Σ_α c_α w^α` at `w = (1, z₁, …, zₙ)` of a homogeneous form of degree `D`. -/
theorem eval_eq_sum_fibreExponent {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ D)
    (z : Fin n → ℂ) :
    MvPolynomial.eval z p = ∑ α : FibreExponent n D,
      p.coeff (tailExponent α) * ∏ l, (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) l ^ α.1 l := by
  classical
  simp only [prod_insertNth_pow]
  rw [MvPolynomial.eval_eq',
    ← Finset.sum_image (f := fun β => p.coeff β * ∏ j, z j ^ β j)
      (fun a _ b _ h => tailExponent_injective h)]
  apply Finset.sum_subset
  · intro β hβ
    obtain ⟨α, rfl⟩ := exists_tailExponent_eq ((MvPolynomial.le_totalDegree hβ).trans hp)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro β _ hβ
    rw [MvPolynomial.notMem_support_iff.mp hβ, zero_mul]

/-- The dehomogenized monomials `w^α` at `w = (1, z)` are linearly independent functions of
`z`. -/
theorem eq_zero_of_sum_fibreExponent {c : FibreExponent n D → ℂ}
    (h : ∀ z : Fin n → ℂ, ∑ α : FibreExponent n D,
      c α * ∏ l, (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) l ^ α.1 l = 0)
    (α : FibreExponent n D) : c α = 0 := by
  classical
  let q : MvPolynomial (Fin n) ℂ := ∑ α', MvPolynomial.monomial (tailExponent α') (c α')
  have hq : q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero, ← h z]
    simp only [q, map_sum, MvPolynomial.eval_monomial, prod_insertNth_pow]
    apply Finset.sum_congr rfl
    intro α' _
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hc := congrArg (fun r : MvPolynomial (Fin n) ℂ => r.coeff (tailExponent α)) hq
  simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    tailExponent_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  simpa using hc

/-- The coefficients of a form of degree `D` in `w₀, …, wₙ` are fixed linear combinations of
its values at the points `w = (1, t)`, `t` in the grid `{0, …, D}ⁿ`. -/
theorem exists_coeff_eq_sum_gridPoint :
    ∃ μ : FibreExponent n D → (Fin n → Fin (D + 1)) → ℂ, ∀ (c : FibreExponent n D → ℂ) α,
      c α = ∑ t, μ α t * ∑ β : FibreExponent n D,
        c β * ∏ l, (Fin.insertNth 0 (1 : ℂ) (gridPoint t) : Fin (n + 1) → ℂ) l ^ β.1 l := by
  classical
  choose μ hμ using fun α : FibreExponent n D ↦
    exists_coeff_eq_sum_eval_gridPoint n D (tailExponent α)
  refine ⟨μ, fun c α ↦ ?_⟩
  let q : MvPolynomial (Fin n) ℂ := ∑ α', MvPolynomial.monomial (tailExponent α') (c α')
  have hdeg : q.totalDegree ≤ D := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun α' _ ↦ ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have hα := (Finset.Nat.mem_antidiagonalTuple).mp α'.2
    rw [Fin.sum_univ_succ] at hα
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ i : Fin n, tailExponent α' i ≤ D
    have : ∑ i : Fin n, tailExponent α' i = ∑ i : Fin n, α'.1 i.succ := rfl
    omega
  have heval : ∀ z, MvPolynomial.eval z q =
      ∑ β : FibreExponent n D,
        c β * ∏ l, (Fin.insertNth 0 (1 : ℂ) z : Fin (n + 1) → ℂ) l ^ β.1 l := by
    intro z
    simp only [q, map_sum, MvPolynomial.eval_monomial, prod_insertNth_pow]
    apply Finset.sum_congr rfl
    intro α' _
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hcoeff : q.coeff (tailExponent α) = c α := by
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      tailExponent_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hcoeff, hμ α q hdeg]
  simp only [heval]

end Exponents

end Langlands.Cohomology.ArtinComparison.TwistFrames
