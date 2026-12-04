import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Local holomorphic branches of simple complex polynomial roots -/

noncomputable section

open Filter Function Polynomial
open scoped Topology

namespace Langlands.Analysis

/-- Evaluation of the parameter polynomials in a polynomial in one other variable. -/
abbrev specializeComplexPolynomial {ι : Type*} (P : Polynomial (MvPolynomial ι ℂ)) (x : ι → ℂ) :
    Polynomial ℂ :=
  P.map (MvPolynomial.eval x)

theorem exists_hasStrictFDerivAt_mvPolynomial_eval {ι B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (p : MvPolynomial ι ℂ) (v : ι → B → ℂ) (x : B)
    (hv : ∀ i, ∃ D : B →L[ℂ] ℂ, HasStrictFDerivAt (v i) D x) :
    ∃ D : B →L[ℂ] ℂ, HasStrictFDerivAt (fun y => p.eval (fun i => v i y)) D x := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa only [MvPolynomial.eval_C] using hasStrictFDerivAt_const c x⟩
  | add p q hp hq =>
      obtain ⟨Dp, hp⟩ := hp
      obtain ⟨Dq, hq⟩ := hq
      exact ⟨Dp + Dq, by simpa only [map_add] using hp.fun_add hq⟩
  | mul_X p i hp =>
      obtain ⟨Dp, hp⟩ := hp
      obtain ⟨Di, hi⟩ := hv i
      exact ⟨_, by simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hi⟩

private theorem specialize_hasStrictFDerivAt {ι : Type*} [Fintype ι]
    (P : Polynomial (MvPolynomial ι ℂ)) (hP : P.Monic) (x : (ι → ℂ) × ℂ) :
    ∃ D : ((ι → ℂ) × ℂ) →L[ℂ] ℂ,
      HasStrictFDerivAt (fun v => (specializeComplexPolynomial P v.1).eval v.2) D x := by
  have hi (i : ℕ) :
      ∃ D : ((ι → ℂ) × ℂ) →L[ℂ] ℂ,
        HasStrictFDerivAt (fun v => (P.coeff i).eval v.1 * v.2 ^ i) D x := by
    obtain ⟨D, hD⟩ := exists_hasStrictFDerivAt_mvPolynomial_eval
      (P.coeff i) (fun j (a : ι → ℂ) => a j) x.1
      (fun j => ⟨_, hasStrictFDerivAt_apply (𝕜 := ℂ) j x.1⟩)
    exact ⟨_, (hD.comp x hasStrictFDerivAt_fst).mul (hasStrictFDerivAt_snd.pow i)⟩
  choose D hD using hi
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), D i, ?_⟩
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.range (P.natDegree + 1)) (fun i _ => hD i)
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  simp only [specializeComplexPolynomial, Polynomial.eval_eq_sum_range, hP.natDegree_map,
    Polynomial.coeff_map]

private theorem exists_simpleRoot_branch {ι : Type*} [Fintype ι]
    (P : Polynomial (MvPolynomial ι ℂ)) (hP : P.Monic) (x : ι → ℂ) (t : ℂ)
    (ht : (specializeComplexPolynomial P x).IsRoot t)
    (hs : (specializeComplexPolynomial P x).Separable) :
    ∃ ψ : (ι → ℂ) → ℂ, ψ x = t ∧
      (∃ D : (ι → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt ψ D x) ∧
      ∀ᶠ y in 𝓝 x, (specializeComplexPolynomial P y).IsRoot (ψ y) := by
  let F : ((ι → ℂ) × ℂ) → ℂ := fun v => (specializeComplexPolynomial P v.1).eval v.2
  let p := specializeComplexPolynomial P x
  have hpderiv : p.derivative.eval t ≠ 0 := by
    intro he
    obtain ⟨A, B, hAB⟩ := hs
    have h := congrArg (Polynomial.evalRingHom t) hAB
    have hroot : (specializeComplexPolynomial P x).eval t = 0 := ht
    have he' : (derivative (specializeComplexPolynomial P x)).eval t = 0 := he
    simp only [map_add, map_mul, Polynomial.coe_evalRingHom, hroot, he', mul_zero,
      add_zero, Polynomial.eval_one, zero_ne_one] at h
  obtain ⟨D, hD⟩ := specialize_hasStrictFDerivAt P hP (x, t)
  change HasStrictFDerivAt F D (x, t) at hD
  have hvertical : HasStrictFDerivAt (fun u => F (x, u))
      (D ∘L ContinuousLinearMap.inr ℂ (ι → ℂ) ℂ) t := by
    convert hD.comp t ((hasStrictFDerivAt_const x t).prodMk (hasStrictFDerivAt_id t)) using 1
    ext
    rfl
  have hd : D ∘L ContinuousLinearMap.inr ℂ (ι → ℂ) ℂ =
      (1 : ℂ →L[ℂ] ℂ).smulRight (p.derivative.eval t) :=
    hvertical.hasFDerivAt.unique (p.hasFDerivAt t)
  have hinv : (D ∘L ContinuousLinearMap.inr ℂ (ι → ℂ) ℂ).IsInvertible := by
    rw [hd]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (1 : ℂ →L[ℂ] ℂ).smulRight (p.derivative.eval t)⁻¹)
    · ext
      simp [hpderiv]
    · ext
      simp [hpderiv]
  let ψ := hD.implicitFunctionOfProdDomain hinv
  refine ⟨ψ, (hD.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl,
    ⟨_, hD.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv⟩, ?_⟩
  have h := hD.eventually_apply_implicitFunctionOfProdDomain hinv
  change ∀ᶠ y in 𝓝 x, (specializeComplexPolynomial P y).eval (ψ y) = p.eval t at h
  simpa only [Polynomial.IsRoot.def, show p.eval t = 0 from ht] using h

/-- The distinct roots of a nonzero complex polynomial. Following Mathlib's convention
`Polynomial.roots 0 = 0`, the zero polynomial gets the empty finset. -/
def complexRootFinset (p : Polynomial ℂ) : Finset ℂ := by
  classical
  exact p.roots.toFinset

theorem mem_complexRootFinset {p : Polynomial ℂ} (hp : p ≠ 0) {t : ℂ} :
    t ∈ complexRootFinset p ↔ p.IsRoot t := by
  classical
  rw [complexRootFinset, Multiset.mem_toFinset, Polynomial.mem_roots hp]

private theorem card_complexRootFinset (p : Polynomial ℂ) (hp : p.Separable) :
    (complexRootFinset p).card = p.natDegree := by
  classical
  rw [complexRootFinset, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hp),
    ← (IsAlgClosed.splits p).natDegree_eq_card_roots]

/-- Near a parameter with simple roots, a monic polynomial family admits
strictly differentiable branches enumerating its roots. -/
theorem exists_localComplexRootBranches {ι : Type*} [Fintype ι]
    (P : Polynomial (MvPolynomial ι ℂ)) (hP : P.Monic) (x : ι → ℂ)
    (hs : ∀ᶠ y in 𝓝 x, (specializeComplexPolynomial P y).Separable) :
    let I := (complexRootFinset (specializeComplexPolynomial P x) : Type)
    ∃ ψ : I → (ι → ℂ) → ℂ,
      (∀ j, ψ j x = j.val ∧ ∃ D : (ι → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (ψ j) D x) ∧
      ∀ᶠ y in 𝓝 x, Injective (fun j => ψ j y) ∧
        Finset.univ.image (fun j => ψ j y) = complexRootFinset (specializeComplexPolynomial P y) := by
  classical
  dsimp only
  let I := (complexRootFinset (specializeComplexPolynomial P x) : Type)
  have hmono (y : ι → ℂ) : (specializeComplexPolynomial P y).Monic := hP.map _
  have hbranch (j : I) := exists_simpleRoot_branch P hP x j.val
    ((mem_complexRootFinset (hmono x).ne_zero).mp j.property) hs.self_of_nhds
  choose ψ he hd hroot using hbranch
  refine ⟨ψ, fun j => ⟨he j, hd j⟩, ?_⟩
  have hdiff (j : I) : ContinuousAt (ψ j) x :=
    ((hd j).choose_spec).continuousAt
  have hn (i j : I) : ∀ᶠ y in 𝓝 x, i ≠ j → ψ i y ≠ ψ j y := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · have hne : ψ i x - ψ j x ≠ 0 := sub_ne_zero.mpr (by simpa only [he] using
          (show i.val ≠ j.val from fun hij => h (Subtype.ext hij)))
      exact ((hdiff i).sub (hdiff j)).eventually_ne hne |>.mono
        (fun _ hy _ => sub_ne_zero.mp hy)
  have hinj : ∀ᶠ y in 𝓝 x, Injective (fun j => ψ j y) := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hn i))] with y hy
    exact fun i j h => by_contra fun hn => hy i j hn h
  filter_upwards [hinj, eventually_all.mpr hroot, hs] with y hy hrooty hsy
  refine ⟨hy, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact (mem_complexRootFinset (hmono y).ne_zero).mpr (hrooty j)
  · rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_coe,
      card_complexRootFinset _ hsy, card_complexRootFinset _ hs.self_of_nhds,
      hP.natDegree_map, hP.natDegree_map]

end Langlands.Analysis
