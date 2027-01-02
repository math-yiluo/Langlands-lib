import Langlands.Representation.Hecke.CornerDetermination
import Langlands.Representation.Hecke.UnimodularStar
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Passing the spherical square bound to matrix coefficients -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open MeasureTheory MeasureTheory.Measure Module
open scoped ComplexConjugate
open HeckeAlgebra

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  [IsMulRightInvariant μ] [IsInvInvariant μ]

omit [IsMulRightInvariant μ] [μ.IsHaarMeasure] in
theorem identity_pairing (X Y : HeckeAlgebra μ) :
    (star X * Y) 1 = ∫ g, conj (X g) * Y g ∂μ := by
  rw [HeckeAlgebra.mul_apply, ← integral_inv_eq_self (fun g => conj (X g) * Y g) μ]
  simp only [HeckeAlgebra.star_apply, mul_one]

omit [IsMulRightInvariant μ] [IsInvInvariant μ] in
private theorem identity_nonneg (X : HeckeAlgebra μ) : 0 ≤ ((star X * X) 1).re := by
  change 0 ≤ RCLike.re (∫ g, toTestFunction μ (star X) g * toTestFunction μ X (g⁻¹ * 1) ∂μ)
  rw [← integral_re (TestFunction.convolutionIntegrand_integrable
    μ (toTestFunction μ (star X)) (toTestFunction μ X) 1)]
  apply integral_nonneg
  intro g
  change 0 ≤ (star X g * X (g⁻¹ * 1)).re
  rw [HeckeAlgebra.star_apply, mul_one, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [IsMulRightInvariant μ] [μ.IsHaarMeasure] in
theorem identity_comm (X Y : HeckeAlgebra μ) : (X * Y) 1 = (Y * X) 1 := by
  rw [HeckeAlgebra.mul_apply, HeckeAlgebra.mul_apply,
    ← integral_inv_eq_self (fun g => X g * Y (g⁻¹ * 1)) μ]
  simp only [inv_inv, mul_one, mul_comm]

private theorem left_contract (e X : HeckeAlgebra μ) (he : star e = e) (he' : e * e = e) :
    ((star (e * X) * (e * X)) 1).re ≤ ((star X * X) 1).re := by
  have h := identity_nonneg (X - e * X)
  have eq : star (X - e * X) * (X - e * X) = star X * X - star (e * X) * (e * X) := by
    rw [star_sub, star_mul, he, sub_mul, mul_sub, mul_sub, mul_assoc (star X) e,
      mul_assoc (star X) e, ← mul_assoc e, he', sub_self, sub_zero]
  rw [eq] at h
  change 0 ≤ ((star X * X) 1 - (star (e * X) * (e * X)) 1).re at h
  rwa [Complex.sub_re, sub_nonneg] at h

private theorem right_contract (e X : HeckeAlgebra μ) (he : star e = e) (he' : e * e = e) :
    ((star (X * e) * (X * e)) 1).re ≤ ((star X * X) 1).re := by
  rw [identity_comm, identity_comm (star X), star_mul, he]
  simpa only [star_mul, he, star_star] using left_contract e (star X) he he'

variable (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

private theorem project_contract (X : HeckeAlgebra μ) :
    ((star (Corner.project μ K hK X) * Corner.project μ K hK X) 1).re ≤
      ((star X * X) 1).re := by
  have hs := star_normalizedIndicator μ K hK
  have he := normalizedIndicator_idempotent μ K hK
  exact (right_contract _ _ hs he).trans (left_contract _ X hs he)

private def translate (g : G) (X : HeckeAlgebra μ) : HeckeAlgebra μ :=
  (toTestFunction μ).symm (TestFunction.leftTranslate g (toTestFunction μ X))

omit [IsMulRightInvariant μ] in
private theorem translate_isometry (g : G) (X : HeckeAlgebra μ) :
    (star (translate g X) * translate g X) 1 = (star X * X) 1 := by
  rw [identity_pairing, identity_pairing]
  exact integral_mul_left_eq_self (fun x => conj (X x) * X x) g⁻¹

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private def boundedForms {A : Type*} (p : A → V) (q : A → ℝ) : Submodule ℂ (Dual ℂ V) where
  carrier := {f | ∃ D : ℝ, 0 ≤ D ∧ ∀ a, ‖f (p a)‖ ^ 2 ≤ D * q a}
  zero_mem' := ⟨0, le_rfl, fun a => by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨D, hD, hg⟩
    refine ⟨2 * (C + D), by positivity, fun a => ?_⟩
    rw [LinearMap.add_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [hf a, hg a, sq_nonneg (‖f (p a)‖ - ‖g (p a)‖)]
  smul_mem' := by
    rintro c f ⟨C, hC, hf⟩
    refine ⟨‖c‖ ^ 2 * C, by positivity, fun a => ?_⟩
    rw [LinearMap.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf a) (sq_nonneg _)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem forms_eq_top {ρ : Representation ℂ G V} (hir : ρ.IsIrreducible)
    (I : OpenSubgroup G) [FiniteDimensional ℂ (fixedVectors ρ I.toSubgroup)]
    (W : Submodule ℂ (Dual ℂ (fixedVectors ρ I.toSubgroup)))
    (l : Dual ℂ V) (v : V) (hv : l v ≠ 0)
    (h : ∀ g, (l.comp (ρ g)).comp (fixedVectors ρ I.toSubgroup).subtype ∈ W) :
    W = ⊤ := by
  have he : W.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change (x : V) = 0
    by_contra hx0
    obtain ⟨c, hc⟩ := orbitCombination_surjective hir hx0 v
    have heq : l.comp (orbitCombination ρ (x : V)) = 0 := by
      apply Finsupp.lhom_ext
      intro g t
      have hzero : l (ρ g x) = 0 := (Submodule.mem_dualCoannihilator x).mp hx _ (h g)
      simp [orbitCombination, hzero]
    apply hv
    rw [← hc]
    exact LinearMap.congr_fun heq c
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), he,
    Submodule.dualAnnihilator_bot]

/-- A square bound on one spherical coefficient bounds every coefficient
obtained by varying the linear form on a finite-dimensional space of fixed vectors. -/
theorem matrix_bound (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (hir : ρ.IsIrreducible)
    (I : OpenSubgroup G) (hI : IsCompact (I : Set G)) (hIK : I ≤ K)
    [FiniteDimensional ℂ (fixedVectors ρ I.toSubgroup)]
    (v : fixedVectors ρ K.toSubgroup) (l : Dual ℂ (fixedVectors ρ K.toSubgroup))
    (hv : l v ≠ 0) (C : ℝ)
    (h : ∀ X : Corner μ K hK, ‖l (cornerAction μ ρ hρ K hK X v)‖ ^ 2 ≤
      C * ((star X * X) 1).re) (f : Dual ℂ (fixedVectors ρ I.toSubgroup)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ X : Corner μ I hI, ‖f (cornerAction μ ρ hρ I hI X
      ⟨v, fun i => v.property ⟨i, hIK i.property⟩⟩)‖ ^ 2 ≤ D * ((star X * X) 1).re := by
  let w : fixedVectors ρ I.toSubgroup := ⟨v, fun i => v.property ⟨i, hIK i.property⟩⟩
  let W := boundedForms (fun X => cornerAction μ ρ hρ I hI X w)
    (fun X => ((star X * X) 1).re)
  let l' := l.comp (fixedProjection μ ρ hρ K hK)
  have hw : W = ⊤ := by
    refine forms_eq_top hir I W l' (v : V) (by simpa [l'] using hv) ?_
    intro g
    refine ⟨|C|, abs_nonneg _, fun X => ?_⟩
    let Y := Corner.toHeckeAlgebra μ I hI X
    let Z := translate g Y
    have he : cornerAction μ ρ hρ K hK (Corner.project μ K hK Z) v =
        fixedProjection μ ρ hρ K hK (ρ g (cornerAction μ ρ hρ I hI X w)) := by
      rw [cornerAction_project, heckeAction_apply, show Z = translate g Y from rfl,
        translate, LinearEquiv.apply_symm_apply, integratedAction_leftTranslate]
      rfl
    change ‖l (fixedProjection μ ρ hρ K hK (ρ g (cornerAction μ ρ hρ I hI X w)))‖ ^ 2 ≤
      |C| * ((star Y * Y) 1).re
    rw [← he, ← translate_isometry g Y]
    refine (h _).trans ?_
    exact mul_le_mul (le_abs_self _) (project_contract K hK Z)
      (identity_nonneg (Corner.toHeckeAlgebra μ K hK (Corner.project μ K hK Z))) (abs_nonneg _)
  exact show f ∈ W from hw.symm ▸ Submodule.mem_top

section Powers

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

private theorem trace_sum_bound (tr : Dual ℂ A) (T : A)
    (h : ∀ i j : ℕ, tr (star (T ^ i) * T ^ j) = if i = j then tr 1 else 0)
    (a : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (N : ℕ) :
    let X := ∑ i ∈ Finset.range N, a i • T ^ i
    (tr (star X * X)).re ≤ (N : ℝ) * |(tr 1).re| := by
  dsimp only
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, star_smul, smul_mul_assoc,
    mul_smul_comm, _root_.map_sum, map_smul, h, smul_eq_mul, Complex.star_def, mul_ite,
    mul_zero, Complex.re_sum]
  refine (Finset.sum_le_sum (s := Finset.range N)
    (g := fun _ => |(tr 1).re|) ?_).trans (by simp)
  intro i hi
  rw [← Complex.re_sum, Finset.sum_ite_eq', ite_eq_left hi, ← mul_assoc, Complex.mul_conj,
    Complex.re_ofReal_mul,
    Complex.normSq_eq_norm_sq]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha i)))

/-- Orthogonal powers force decay in the sense that a coefficient with a
square bound cannot be a nonvanishing geometric progression of ratio at
least one in absolute value. -/
theorem incompatible_powers (tr : Dual ℂ A) (T : A)
    (h : ∀ i j : ℕ, tr (star (T ^ i) * T ^ j) = if i = j then tr 1 else 0)
    (l : Dual ℂ A) (D : ℝ) (hD : 0 ≤ D)
    (hl : ∀ X, ‖l X‖ ^ 2 ≤ D * (tr (star X * X)).re)
    (z w : ℂ) (hz : 1 ≤ ‖z‖) (hw : w ≠ 0)
    (he : ∀ n : ℕ, l (T ^ n) = z ^ n * w) : False := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
  let a := fun n : ℕ => (z ^ n)⁻¹
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    rw [show a n = (z ^ n)⁻¹ by rfl, norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (D * |(tr 1).re| / ‖w‖ ^ 2)
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ (by positivity)] at hN
  let X := ∑ i ∈ Finset.range N, a i • T ^ i
  have hx : l X = (N : ℂ) * w := by
    simp only [X, _root_.map_sum, map_smul, smul_eq_mul, he, a,
      inv_mul_cancel_left₀ (pow_ne_zero _ hz0)]
    simp
  have hle := (hl X).trans (mul_le_mul_of_nonneg_left (trace_sum_bound tr T h a ha N) hD)
  rw [hx, norm_mul, Complex.norm_natCast, mul_pow] at hle
  exact (mul_lt_mul_of_pos_left hN hN0).not_ge (by convert hle using 1 <;> ring)

end Powers

end Langlands.Hecke.SphericalTranslation
