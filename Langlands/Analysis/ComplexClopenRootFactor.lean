import Langlands.Analysis.ComplexLinePolynomialGrowth
import Langlands.Analysis.ComplexMonicFactorGrowth
import Langlands.Analysis.ComplexMonicRootBranches

/-! # Algebraic factors defined by clopen sets of simple roots -/

noncomputable section

open Filter Function Polynomial Set
open scoped Topology

namespace Langlands.Analysis

variable {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℂ)) (g : MvPolynomial (Fin n) ℂ)

/-- The root locus of `P` over the parameter tuples where `g` does not vanish. -/
abbrev ComplexRootLocus :=
  {w : (Fin n → ℂ) × ℂ // g.eval w.1 ≠ 0 ∧ (specializeComplexPolynomial P w.1).IsRoot w.2}

private def rootSelected (C : Set (ComplexRootLocus P g)) (x : Fin n → ℂ) (t : ℂ) : Prop :=
  ∃ h : g.eval x ≠ 0 ∧ (specializeComplexPolynomial P x).IsRoot t,
    (⟨(x, t), h⟩ : ComplexRootLocus P g) ∈ C

private theorem rootSelected_iff {C : Set (ComplexRootLocus P g)} {x : Fin n → ℂ} {t : ℂ}
    (h : g.eval x ≠ 0 ∧ (specializeComplexPolynomial P x).IsRoot t) :
    rootSelected P g C x t ↔ (⟨(x, t), h⟩ : ComplexRootLocus P g) ∈ C :=
  ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨h, hc⟩⟩

/-- The monic product of the factors `X - C t` over `t ∈ complexRootFinset P_x` with `(x, t) ∈ C`,
where `P_x` is the specialization at `x`. When `P_x = 0` the root finset is empty and the
product is `1`. -/
def clopenRootFactor (C : Set (ComplexRootLocus P g)) (x : Fin n → ℂ) : Polynomial ℂ := by
  classical
  exact ∏ t ∈ (complexRootFinset (specializeComplexPolynomial P x)).filter (rootSelected P g C x),
    (X - Polynomial.C t)

theorem clopenRootFactor_monic (C : Set (ComplexRootLocus P g)) (x : Fin n → ℂ) :
    (clopenRootFactor P g C x).Monic := by
  classical
  exact Polynomial.monic_prod_X_sub_C id _

theorem clopenRootFactor_mul_compl
    (hP : P.Monic) (C : Set (ComplexRootLocus P g)) {x : Fin n → ℂ}
    (hg : g.eval x ≠ 0) (hs : (specializeComplexPolynomial P x).Separable) :
    clopenRootFactor P g C x * clopenRootFactor P g Cᶜ x = specializeComplexPolynomial P x := by
  classical
  let p := specializeComplexPolynomial P x
  have hm : p.Monic := hP.map _
  have he :
      (complexRootFinset p).filter (rootSelected P g Cᶜ x) =
        (complexRootFinset p).filter (fun t => ¬ rootSelected P g C x t) := by
    ext t
    simp only [Finset.mem_filter]
    refine and_congr_right (fun ht => ?_)
    have h := And.intro hg ((mem_complexRootFinset hm.ne_zero).mp ht)
    rw [rootSelected_iff P g (C := Cᶜ) h, rootSelected_iff P g (C := C) h, mem_compl_iff]
  change (∏ t ∈ (complexRootFinset p).filter (rootSelected P g C x), (X - Polynomial.C t)) *
    (∏ t ∈ (complexRootFinset p).filter (rootSelected P g Cᶜ x), (X - Polynomial.C t)) = p
  rw [he, Finset.prod_filter_mul_prod_filter_not]
  have h := (IsAlgClosed.splits p).eq_prod_roots_of_monic hm
  change ((complexRootFinset p).val.map (fun t => X - Polynomial.C t)).prod = p
  rw [complexRootFinset, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hs)]
  exact h.symm

private theorem eventually_rootSelected_of_mem {C : Set (ComplexRootLocus P g)}
    (hC : IsOpen C) {x : Fin n → ℂ} {t : ℂ} {ψ : (Fin n → ℂ) → ℂ}
    (hψ : ψ x = t) (hcont : ContinuousAt ψ x) (hsel : rootSelected P g C x t)
    (hr : ∀ᶠ y in 𝓝 x, g.eval y ≠ 0 ∧ (specializeComplexPolynomial P y).IsRoot (ψ y)) :
    ∀ᶠ y in 𝓝 x, rootSelected P g C y (ψ y) := by
  obtain ⟨hxt, hsel⟩ := hsel
  obtain ⟨W, hW, hWC⟩ := isOpen_induced_iff.mp hC
  have hxW : (x, ψ x) ∈ W := by
    rw [hψ]
    change (⟨(x, t), hxt⟩ : ComplexRootLocus P g) ∈ Subtype.val ⁻¹' W
    rw [hWC]
    exact hsel
  have hmap : ContinuousAt (fun y => (y, ψ y)) x := continuousAt_id.prodMk hcont
  filter_upwards [hmap.tendsto.eventually_mem (hW.mem_nhds hxW), hr] with y hyW hy
  refine ⟨hy, ?_⟩
  rw [← hWC]
  exact hyW

private theorem eventually_rootSelected_iff {C : Set (ComplexRootLocus P g)}
    (hC : IsClopen C) {x : Fin n → ℂ} {t : ℂ} {ψ : (Fin n → ℂ) → ℂ}
    (hxt : g.eval x ≠ 0 ∧ (specializeComplexPolynomial P x).IsRoot t)
    (hψ : ψ x = t) (hcont : ContinuousAt ψ x)
    (hr : ∀ᶠ y in 𝓝 x, g.eval y ≠ 0 ∧ (specializeComplexPolynomial P y).IsRoot (ψ y)) :
    ∀ᶠ y in 𝓝 x, rootSelected P g C y (ψ y) ↔ rootSelected P g C x t := by
  by_cases h : rootSelected P g C x t
  · exact (eventually_rootSelected_of_mem P g hC.2 hψ hcont h hr).mono
      fun _ hy => iff_of_true hy h
  · have h' : rootSelected P g Cᶜ x t :=
      (rootSelected_iff P g hxt).mpr (fun hx => h ((rootSelected_iff P g hxt).mpr hx))
    exact (eventually_rootSelected_of_mem P g hC.compl.2 hψ hcont h' hr).mono
      (fun _ ⟨hy, hyC⟩ => iff_of_false (fun hy' => hyC ((rootSelected_iff P g hy).mp hy')) h)

private theorem differentiableAt_clopenRootFactor_coeff (hP : P.Monic)
    (hsep : ∀ x, g.eval x ≠ 0 → (specializeComplexPolynomial P x).Separable)
    (C : Set (ComplexRootLocus P g)) (hC : IsClopen C)
    {x : Fin n → ℂ} (hx : g.eval x ≠ 0) (k : ℕ) :
    DifferentiableAt ℂ (fun y => (clopenRootFactor P g C y).coeff k) x := by
  classical
  let I := (complexRootFinset (specializeComplexPolynomial P x) : Type)
  have hg : ∀ᶠ y in 𝓝 x, g.eval y ≠ 0 :=
    (MvPolynomial.continuous_eval g).continuousAt.eventually_ne hx
  obtain ⟨ψ, hψ, hroots⟩ := exists_localComplexRootBranches P hP x (hg.mono fun y hy => hsep y hy)
  have hroot (j : I) : ∀ᶠ y in 𝓝 x, (specializeComplexPolynomial P y).IsRoot (ψ j y) :=
    hroots.mono fun y ⟨_, he⟩ => (mem_complexRootFinset (hP.map (MvPolynomial.eval y)).ne_zero).mp
      (he ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hmem (j : I) : ∀ᶠ y in 𝓝 x, rootSelected P g C y (ψ j y) ↔ rootSelected P g C x j.val :=
    eventually_rootSelected_iff P g hC
      ⟨hx, (mem_complexRootFinset (hP.map (MvPolynomial.eval x)).ne_zero).mp j.property⟩
      (hψ j).1 ((hψ j).2.choose_spec.continuousAt) (hg.and (hroot j))
  let S : Finset I := Finset.univ.filter (fun j => rootSelected P g C x j.val)
  let Q : Polynomial (MvPolynomial I ℂ) := ∏ j ∈ S, (X - Polynomial.C (MvPolynomial.X j))
  have hEq : (fun y => (clopenRootFactor P g C y).coeff k) =ᶠ[𝓝 x]
      fun y => (Q.coeff k).eval (fun j => ψ j y) := by
    filter_upwards [hroots, eventually_all.mpr hmem] with y ⟨hinj, hR⟩ hy
    have hfilter : (complexRootFinset (specializeComplexPolynomial P y)).filter
          (rootSelected P g C y) = S.image (fun j => ψ j y) := by
      rw [← hR]
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        exact ⟨j, (hy j).mp hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, (hy j).mpr hj⟩
    have heq : clopenRootFactor P g C y = Q.map (MvPolynomial.eval fun j => ψ j y) := by
      rw [clopenRootFactor, hfilter, Finset.prod_image hinj.injOn]
      change (∏ j ∈ S, (X - Polynomial.C (ψ j y))) = (Polynomial.mapRingHom _) Q
      simp only [Q, map_prod, map_sub, Polynomial.coe_mapRingHom, Polynomial.map_X,
        Polynomial.map_C, MvPolynomial.eval_X]
    rw [heq, Polynomial.coeff_map]
  obtain ⟨_, hD⟩ := exists_hasStrictFDerivAt_mvPolynomial_eval (Q.coeff k) ψ x (fun j => (hψ j).2)
  exact hEq.differentiableAt_iff.mpr hD.differentiableAt

/-- The product attached to a clopen set of simple roots is the specialization
of a polynomial in the parameters. -/
theorem exists_polynomial_clopenRootFactor (hP : P.Monic)
    (hsep : ∀ x, g.eval x ≠ 0 → (specializeComplexPolynomial P x).Separable)
    (hU : ∃ x : Fin n → ℂ, g.eval x ≠ 0)
    (C : Set (ComplexRootLocus P g)) (hC : IsClopen C) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ), ∀ x, g.eval x ≠ 0 →
      specializeComplexPolynomial Q x = clopenRootFactor P g C x := by
  obtain ⟨d, A, hA, hgrowth⟩ := exists_monicFactor_coeff_growth P hP
  have hcoeff (k : ℕ) : ∃ q : MvPolynomial (Fin n) ℂ,
      ∀ x, g.eval x ≠ 0 → q.eval x = (clopenRootFactor P g C x).coeff k := by
    obtain ⟨q, hq⟩ := exists_mvPolynomial_of_line_holomorphy_and_growth g
      (fun x => (clopenRootFactor P g C x).coeff k) hU d (by
        intro a b _
        constructor
        · intro z hz
          apply DifferentiableAt.differentiableWithinAt
          apply (differentiableAt_clopenRootFactor_coeff P g hP hsep C hC hz k).comp z
          change DifferentiableAt ℂ (fun z : ℂ => a + z • (b - a)) z
          exact (differentiableAt_const a).add (differentiableAt_id.smul_const _)
        · let B := 1 + ‖a‖ + ‖b - a‖
          refine ⟨A * B ^ d, by positivity, fun z hz => ?_⟩
          let x := complexAffineLine a b z
          have h := hgrowth x (clopenRootFactor P g C x) (clopenRootFactor P g Cᶜ x)
            (clopenRootFactor_monic P g C x) (clopenRootFactor_monic P g Cᶜ x)
            (clopenRootFactor_mul_compl P g hP C hz (hsep x hz)) k
          refine h.trans ?_
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (max_norm_complexAffineLine_le a b z) d) hA)
    exact ⟨q, fun x hx => hq hx⟩
  choose Q hQ using hcoeff
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (Q k), fun x hx => ?_⟩
  have hmul := clopenRootFactor_mul_compl P g hP C hx (hsep x hx)
  have hdeg : (clopenRootFactor P g C x).natDegree ≤ P.natDegree := by
    rw [← hP.natDegree_map (MvPolynomial.eval x)]
    change _ ≤ (specializeComplexPolynomial P x).natDegree
    rw [← hmul, Polynomial.natDegree_mul
      (clopenRootFactor_monic P g C x).ne_zero (clopenRootFactor_monic P g Cᶜ x).ne_zero]
    exact Nat.le_add_right _ _
  change (Polynomial.mapRingHom (MvPolynomial.eval x)) _ = _
  rw [map_sum, (clopenRootFactor P g C x).as_sum_range' _ (Nat.lt_succ_of_le hdeg)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.coe_mapRingHom, Polynomial.map_monomial, hQ k x hx]

end Langlands.Analysis
