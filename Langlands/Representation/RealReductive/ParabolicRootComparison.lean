import Langlands.Algebra.HarishChandra.ParabolicIndependence
import Langlands.Representation.RealReductive.ParabolicCartanComparison
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace

/-! # The positive roots of a parabolic and its zero Levi -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCentralRadical
open LieAlgebra (ad ad_apply)
open LieModule (mem_weightSpace)
open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {H : LieSubalgebra ℝ R.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H) (hz : ZeroLeviLieAlgebraStatement.{u, v})
  (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸))

local notation "HC" => complexifiedLieSubalgebra H
local notation "TC" => complexifiedLieSubalgebra T
local notation "q" => P.cartanZeroLeviProjection e
local notation "i" => P.cartanZeroLeviInclusion e
local notation "j" => P.complexZeroLeviInclusion hz
local notation "X₀" => P.cartanRegularElement e

include he in
theorem complexZeroLeviInclusion_mem_weightSpace {α : TC →ₗ[ℂ] ℂ}
    {x : P.zeroLevi.complexLieAlgebra} (hx : x ∈ LieModule.weightSpace _ ⇑α) :
    j x ∈ LieModule.weightSpace R.complexLieAlgebra ⇑(α.comp q) := by
  rw [mem_weightSpace]
  intro h
  change ⁅(h : R.complexLieAlgebra), j x⁆ = α (q h) • j x
  have hact : ⁅(q h : P.zeroLevi.complexLieAlgebra), x⁆ = α (q h) • x :=
    (mem_weightSpace _ _).mp hx (q h)
  rw [P.lie_cartan_complexZeroLeviInclusion e hz he, hact, map_smul]

include he in
private theorem restrict_weight_of_eval_zero {α : HC →ₗ[ℂ] ℂ}
    {x : R.complexLieAlgebra} (hx : x ∈ LieModule.weightSpace _ ⇑α) (hx₀ : x ≠ 0)
    (hα : ⇑α ≠ 0) (hα₀ : α X₀ = 0) :
    ∃ y ∈ LieModule.weightSpace P.zeroLevi.complexLieAlgebra ⇑(α.comp i),
      j y = x ∧ α = (α.comp i).comp q := by
  have hxlie (h : HC) : ⁅(h : R.complexLieAlgebra), x⁆ = α h • x :=
    (mem_weightSpace _ _).mp hx h
  have hxker : x ∈ LinearMap.ker (ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] P.regularLie)) := by
    rw [LinearMap.mem_ker, ad_apply, ← P.cartanRegularElement_coe e he, hxlie, hα₀, zero_smul]
  rw [← P.complexLeviInclusion_range] at hxker
  obtain ⟨v, hv⟩ := hxker
  change P.complexLeviInclusion v = x at hv
  obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
    by_contra! h
    exact hα (funext h)
  have hbracket := P.lie_complexLeviInclusion hz (P.cartanLeviInclusion e hz h) v
  rw [P.complexLeviInclusion_cartanLeviInclusion e hz he h, hv, hxlie] at hbracket
  let y := (α h)⁻¹ • ⁅baseChangeHom (K := ℂ) (P.leviZeroProjection hz)
      (P.cartanLeviInclusion e hz h), baseChangeHom (K := ℂ) (P.leviZeroProjection hz) v⁆
  have hj : j y = x := by
    dsimp only [y]
    rw [map_smul, ← hbracket, inv_smul_smul₀ hh]
  have hy : y ∈ LieModule.weightSpace P.zeroLevi.complexLieAlgebra ⇑(α.comp i) := by
    rw [mem_weightSpace]
    intro t
    have hact := P.lie_cartan_complexZeroLeviInclusion e hz he (i t) y
    rw [P.cartanZeroLeviProjection_inclusion e, hj, hxlie] at hact
    change ⁅(t : P.zeroLevi.complexLieAlgebra), y⁆ = α (i t) • y
    apply P.complexZeroLeviInclusion_injective hz
    rw [map_smul, hj]
    exact hact.symm
  refine ⟨y, hy, hj, ?_⟩
  ext t
  apply smul_left_injective ℂ hx₀
  calc
    α t • x = ⁅(t : R.complexLieAlgebra), x⁆ := (hxlie t).symm
    _ = j ⁅(q t : P.zeroLevi.complexLieAlgebra), y⁆ := by
      rw [← hj, P.lie_cartan_complexZeroLeviInclusion e hz he]
    _ = ((α.comp i).comp q) t • x := by
      have hact : ⁅(q t : P.zeroLevi.complexLieAlgebra), y⁆ = α (i (q t)) • y :=
        (mem_weightSpace _ _).mp hy (q t)
      rw [hact, map_smul, hj]
      rfl

private theorem exists_small_sign_perturbation {I : Type*} [Fintype I] (d r : I → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a,
      (0 < d a + ε * r a ↔ 0 < d a ∨ (d a = 0 ∧ 0 < r a)) ∧
      (d a + ε * r a ≠ 0 ↔ d a ≠ 0 ∨ r a ≠ 0) := by
  classical
  let bound := 1 + ∑ a, |r a| / |d a|
  have hb : 0 < bound := by dsimp [bound]; positivity
  have hε : 0 < 1 / bound := one_div_pos.mpr hb
  refine ⟨1 / bound, hε, fun a => ?_⟩
  by_cases ha : d a = 0
  · rw [ha, zero_add, mul_pos_iff_of_pos_left hε]
    simp only [lt_irrefl, false_or, eq_self, true_and, ne_eq, not_true_eq_false, mul_eq_zero, hε.ne']
  have hle : |r a| / |d a| ≤ ∑ a, |r a| / |d a| :=
    Finset.single_le_sum (f := fun a => |r a| / |d a|) (fun _ _ => by positivity) (Finset.mem_univ a)
  have hlt : (1 / bound) * |r a| < |d a| := by
    have h : |r a| / |d a| < bound := by dsimp [bound]; linarith
    have hd := (div_lt_iff₀ (abs_pos.mpr ha)).mp h
    rw [one_div_mul_eq_div]
    exact (div_lt_iff₀ hb).mpr (by simpa only [mul_comm] using hd)
  have hadd := abs_lt.mp (show |(1 / bound) * r a| < |d a| by
    rwa [abs_mul, abs_of_pos hε])
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [abs_of_neg hneg] at hadd
    have h : d a + (1 / bound) * r a < 0 := by linarith
    simp only [h.not_gt, hneg.not_gt, ne_eq, ha, h.ne, false_and, or_false, iff_self, true_and,
      not_false_eq_true, true_or]
  · rw [abs_of_pos hpos] at hadd
    have h : 0 < d a + (1 / bound) * r a := by linarith
    simp only [h, hpos, ne_eq, ha, h.ne', false_and, or_false, iff_self, true_and,
      not_false_eq_true, true_or]

include he in
private theorem weight_eval_regularElement_real (B : WeightBasis HC) (a : Fin B.n) :
    B.w a X₀ = ((B.w a X₀).re : ℂ) := by
  apply P.regularComplexAdjoint_eigenvalue_isReal (B.b.ne_zero a)
  rw [← P.cartanRegularElement_coe e he]
  exact (mem_weightSpace _ _).mp (B.mem a) X₀

include he in
private theorem weight_eval_regularElement_re_eq_zero (B : WeightBasis HC) (a : Fin B.n) :
    (B.w a X₀).re = 0 ↔ B.w a X₀ = 0 := by
  have hreal := P.weight_eval_regularElement_real e he B a
  exact ⟨fun h => by rw [h] at hreal; simpa only [Complex.ofReal_zero] using hreal,
    fun h => by rw [h, Complex.zero_re]⟩

include he in
private theorem exists_cartanSignPerturbation (B : WeightBasis HC) (Y : TC) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a,
      let Z := X₀ + (ε : ℂ) • i Y
      (0 < (B.w a Z).re ↔
        0 < (B.w a X₀).re ∨ (B.w a X₀ = 0 ∧ 0 < (B.w a (i Y)).re)) ∧
      ((B.w a Z).re ≠ 0 ↔ B.w a X₀ ≠ 0 ∨ (B.w a (i Y)).re ≠ 0) := by
  obtain ⟨ε, hε, h⟩ := exists_small_sign_perturbation
    (fun a => (B.w a X₀).re) (fun a => (B.w a (i Y)).re)
  refine ⟨ε, hε, fun a => ?_⟩
  dsimp only
  rw [B.re_add_smul]
  simpa only [ne_eq, P.weight_eval_regularElement_re_eq_zero e he B a] using h a

include hz he in
private theorem leviHalfSum_eq (B : WeightBasis HC) (C : WeightBasis TC) (Y : TC) :
    B.leviHalfSum X₀ (i Y) = (C.rho Y).comp q := by
  classical
  let S := Finset.univ.filter fun a : Fin C.n => 0 < (C.w a Y).re
  let S' := Finset.univ.filter fun b : Fin B.n => B.w b X₀ = 0 ∧ 0 < (B.w b (i Y)).re
  have hmatch (a) (_ : a ∈ S) : ∃ b, B.w b = (C.w a).comp q := by
    have hne : j (C.b a) ≠ 0 := fun h =>
      C.b.ne_zero a (P.complexZeroLeviInclusion_injective hz (h.trans (map_zero _).symm))
    obtain ⟨b, hb⟩ := B.exists_index <| weightSpace_ne_bot_of_mem
      (P.complexZeroLeviInclusion_mem_weightSpace e hz he (C.mem a)) hne
    exact ⟨b, LinearMap.coe_injective hb⟩
  choose f hf using hmatch
  have hsum (h : HC) : ∑ a ∈ S, C.w a (q h) = ∑ b ∈ S', B.w b h := by
    refine Finset.sum_bij f ?_ ?_ ?_ ?_
    · intro a ha
      have hpos := (Finset.mem_filter.mp ha).2
      simpa only [S', Finset.mem_filter, Finset.mem_univ, true_and, hf a ha,
        LinearMap.comp_apply, P.cartanZeroLeviProjection_regularElement,
        P.cartanZeroLeviProjection_inclusion, map_zero] using hpos
    · intro a ha a' ha' hab
      apply C.line' a a' (C.ne_zero_of_re_ne_zero (Finset.mem_filter.mp ha).2.ne')
      funext t
      have heq : B.w (f a ha) (i t) = B.w (f a' ha') (i t) := congrArg (fun b => B.w b (i t)) hab
      simpa only [hf a ha, hf a' ha', LinearMap.comp_apply,
        P.cartanZeroLeviProjection_inclusion] using heq
    · intro b hb
      obtain ⟨hzero, hpos⟩ := (Finset.mem_filter.mp hb).2
      have hne := B.ne_zero_of_re_ne_zero hpos.ne'
      obtain ⟨y, hy, hjy, hw⟩ :=
        P.restrict_weight_of_eval_zero e hz he (B.mem b) (B.b.ne_zero b) hne hzero
      have hy₀ : y ≠ 0 := fun h => B.b.ne_zero b (hjy.symm.trans (by rw [h, map_zero]))
      obtain ⟨a, ha⟩ := C.exists_index (weightSpace_ne_bot_of_mem hy hy₀)
      have haw : C.w a = (B.w b).comp i := LinearMap.coe_injective ha
      have haS : a ∈ S := by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        haw, LinearMap.comp_apply] using hpos
      refine ⟨a, haS, (B.line b (f a haS) hne ?_).symm⟩
      rw [hf a haS, haw]
      exact hw
    · intro a ha
      rw [hf a ha, LinearMap.comp_apply]
  ext h
  simp only [WeightBasis.leviHalfSum, WeightBasis.rho, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.sum_apply]
  rw [hsum h]

include he in
private theorem map_positiveRootSubmodule_zeroLevi (B : WeightBasis HC) (Y : TC) (Z : HC)
    (hpos : ∀ a, B.w a X₀ = 0 → 0 < (B.w a (i Y)).re → 0 < (B.w a Z).re) :
    ∀ x ∈ positiveRootSubmodule TC Y, j x ∈ positiveRootSubmodule HC Z := by
  intro x hx
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx =>
    induction hx using Submodule.iSup_induction' with
    | mem hχ x hx =>
      by_cases hx₀ : x = 0
      · rw [hx₀, map_zero]
        exact Submodule.zero_mem _
      let α := weightForm (weightSpace_ne_bot_of_mem hx hx₀)
      have hjx := P.complexZeroLeviInclusion_mem_weightSpace e hz he (α := α) hx
      have hjx₀ : j x ≠ 0 := fun h =>
        hx₀ (P.complexZeroLeviInclusion_injective hz (h.trans (map_zero _).symm))
      obtain ⟨a, ha⟩ := B.exists_index (weightSpace_ne_bot_of_mem hjx hjx₀)
      have haw : B.w a = α.comp q := LinearMap.coe_injective ha
      have hzero : B.w a X₀ = 0 := by
        rw [haw, LinearMap.comp_apply, P.cartanZeroLeviProjection_regularElement, map_zero]
      have hpos' : 0 < (B.w a (i Y)).re := by
        rw [haw, LinearMap.comp_apply, P.cartanZeroLeviProjection_inclusion]
        exact hχ
      rw [← haw] at hjx
      exact mem_positiveRootSubmodule (hpos a hzero hpos') hjx
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x x' _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x x' _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

include he in
/-- The positive system extending a zero-Levi chamber and the parabolic nilradical. Its
half-sum splits into the zero-Levi half-sum and the character of the nilradical. -/
theorem exists_cartanPositiveSystem (B : WeightBasis HC) (C : WeightBasis TC)
    (Y : TC) (hY : IsRealRegular TC Y) :
    ∃ Z : HC, IsRealRegular HC Z ∧
      P.complexNilradical.toSubmodule ≤ positiveRootSubmodule HC Z ∧
      (∀ x ∈ positiveRootSubmodule TC Y, j x ∈ positiveRootSubmodule HC Z) ∧
      B.rho Z = (C.rho Y).comp q +
        (P.leviEvaluationShift 0).comp (P.cartanLeviInclusion e hz) := by
  classical
  obtain ⟨ε, _, hsign⟩ := P.exists_cartanSignPerturbation e he B Y
  let Z := X₀ + (ε : ℂ) • i Y
  have hZ : IsRealRegular HC Z := by
    rw [B.isRealRegular_iff]
    intro a ha
    apply (hsign a).2.mpr
    by_cases hzero : B.w a X₀ = 0
    · right
      obtain ⟨y, hy, hjy, hw⟩ :=
        P.restrict_weight_of_eval_zero e hz he (B.mem a) (B.b.ne_zero a) ha hzero
      have hy₀ : y ≠ 0 := fun h => B.b.ne_zero a (hjy.symm.trans (by rw [h, map_zero]))
      have hn : ⇑((B.w a).comp i) ≠ 0 := fun h => ha (funext fun t => by
        change B.w a t = 0
        rw [hw]
        exact DFunLike.congr_fun (LinearMap.coe_injective h :
          (B.w a).comp i = (0 : TC →ₗ[ℂ] ℂ)) (q t))
      exact hY _ hn (weightSpace_ne_bot_of_mem hy hy₀)
    · exact Or.inl hzero
  let S := Finset.univ.filter fun a : Fin B.n => 0 < (B.w a X₀).re
  have hB (a : Fin B.n) :
      ⁅(1 : ℂ) ⊗ₜ[ℝ] P.regularLie, B.b a⁆ = ((B.w a X₀).re : ℂ) • B.b a := by
    rw [← P.cartanRegularElement_coe e he]
    exact (mem_weightSpace _ _).mp (B.mem a) X₀ |>.trans
      (congrArg (· • B.b a) (P.weight_eval_regularElement_real e he B a))
  have hN : P.complexNilradical.toSubmodule = Submodule.span ℂ (B.b '' ↑S) := by
    rw [P.complexNilradical_eq_span_positive B.b _ hB]
    congr 2
    ext a
    simp [S]
  have hpos : P.complexNilradical.toSubmodule ≤ positiveRootSubmodule HC Z := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact mem_positiveRootSubmodule ((hsign a).1.mpr (Or.inl (Finset.mem_filter.mp ha).2))
      (B.mem a)
  have hlevi := P.map_positiveRootSubmodule_zeroLevi e hz he B Y Z
    (fun a hzero hpos => (hsign a).1.mpr (Or.inr ⟨hzero, hpos⟩))
  refine ⟨Z, hZ, hpos, hlevi, ?_⟩
  have hsplit : Finset.univ.filter (fun a => 0 < (B.w a Z).re) =
      S ∪ Finset.univ.filter (fun a => B.w a X₀ = 0 ∧ 0 < (B.w a (i Y)).re) := by
    ext a
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hsign a).1
  have hdisj : Disjoint S (Finset.univ.filter fun a => B.w a X₀ = 0 ∧ 0 < (B.w a (i Y)).re) := by
    rw [Finset.disjoint_filter]
    intro a _ hpositive hzero
    rw [hzero.1, Complex.zero_re] at hpositive
    exact lt_irrefl 0 hpositive
  have hrho : B.rho Z = (2 : ℂ)⁻¹ • ∑ a ∈ S, B.w a + B.leviHalfSum X₀ (i Y) := by
    rw [WeightBasis.rho, hsplit, Finset.sum_union hdisj, smul_add, WeightBasis.leviHalfSum]
  rw [hrho, P.leviHalfSum_eq e hz he B C Y, add_comm]
  congr 1
  ext h
  let F := ad ℂ R.complexLieAlgebra (P.complexLeviInclusion (P.cartanLeviInclusion e hz h))
  have hF (a : Fin B.n) : F (B.b a) = B.w a h • B.b a := by
    dsimp only [F]
    rw [ad_apply, P.complexLeviInclusion_cartanLeviInclusion e hz he]
    exact (mem_weightSpace _ _).mp (B.mem a) h
  have hmaps : Set.MapsTo F P.complexNilradical.toSubmodule P.complexNilradical.toSubmodule := by
    change P.complexNilradical.toSubmodule ≤ P.complexNilradical.toSubmodule.comap F
    rw [hN, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    change F (B.b a) ∈ Submodule.span ℂ (B.b '' ↑S)
    rw [hF]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
  have htrace := P.two_mul_leviEvaluationShift_zero_eq_trace
    (P.cartanLeviInclusion e hz h) hmaps
  change 2 * P.leviEvaluationShift 0 (P.cartanLeviInclusion e hz h) =
    LinearMap.trace ℂ _ (F.restrict hmaps) at htrace
  rw [trace_restrict_span_eigen B.b (fun a => B.w a h) F hF S hN hmaps] at htrace
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  linear_combination -(2 : ℂ)⁻¹ * htrace

end Langlands.RealReductive.ParabolicPair
