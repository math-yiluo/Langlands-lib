import Mathlib.Algebra.Lie.Sl2
import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Langlands.LinearAlgebra.ReflectionGalleryStabilizer

/-! # Regular orbits of the root reflection group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open LieAlgebra LieModule Langlands.LinearAlgebra.FiniteHyperplaneSegment

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] (H : LieSubalgebra ℂ L)

/-- Root and normalized coroot indexing a generator of `rootReflectionGroup`. -/
@[ext] structure ReflectionRoot where
  root : H →ₗ[ℂ] ℂ
  coroot : H
  two : root coroot = 2
  bracket : ∃ e f : L, e ∈ weightSpace L ⇑root ∧ f ∈ weightSpace L (-⇑root) ∧ ⁅e, f⁆ = (coroot : L)

namespace ReflectionRoot

variable {H}
local notation "V" => H →ₗ[ℂ] ℂ
local notation "W" => rootReflectionGroup H

variable (i j : ReflectionRoot H)

theorem root_ne_zero : i.root ≠ 0 := fun h => two_ne_zero (i.two.symm.trans (by simp [h]))

theorem weightSpace_ne_bot : weightSpace L ⇑i.root ≠ ⊥ := by
  obtain ⟨e, f, he, _, hef⟩ := i.bracket
  intro h
  have he0 : e = 0 := by rw [h] at he; exact he
  have hc : i.coroot = 0 := Subtype.ext (by simpa [he0] using hef.symm)
  exact two_ne_zero (i.two.symm.trans (by simp [hc]))

/-- The reflection of the dual Cartan associated to the normalized root. -/
def reflection : W := by
  let s : V ≃ₗ[ℂ] V := LinearEquiv.ofInvolutive
    (LinearMap.id - (LinearMap.applyₗ (R := ℂ) i.coroot).smulRight i.root) (by
      intro Λ
      change Λ - Λ i.coroot • i.root - (Λ - Λ i.coroot • i.root) i.coroot • i.root = Λ
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, i.two]
      module)
  refine ⟨s, Subgroup.subset_closure ?_⟩
  obtain ⟨e,f,he,hf,hef⟩ := i.bracket
  exact ⟨i.root, i.coroot, e, f, he, hf, hef, i.two, fun _ => rfl⟩

theorem reflection_apply (Λ : V) : i.reflection.val Λ = Λ - Λ i.coroot • i.root := rfl

theorem reflection_mul_self : i.reflection * i.reflection = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro Λ
  change i.reflection.val (i.reflection.val Λ) = Λ
  rw [reflection_apply, reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, i.two]
  module

private theorem reflection_root : i.reflection.val i.root = -i.root := by
  rw [reflection_apply, i.two, two_smul, sub_add_cancel_left]

variable [FiniteDimensional ℂ L] (hC : IsSplitCartan H)
include hC

private theorem fixed_of_fixed_sub (w : W) (x : V)
    (h : w.val (w.val x - x) = w.val x - x) : w.val x = x := by
  let : Finite W := hC.finite_rootReflectionGroup
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite w)
  have heq (k : ℕ) : (w ^ k : W).val x = x + (k : ℂ) • (w.val x - x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change w.val ((w ^ k : W).val x) = _
      rw [ih, map_add, map_smul, h, Nat.cast_succ]
      module
  have ht := heq n
  rw [he] at ht
  change x = x + _ at ht
  exact sub_eq_zero.mp ((smul_eq_zero.mp (add_left_cancel (a := x)
    ((add_zero x).trans ht)).symm).resolve_left (by exact_mod_cast hn.ne'))

/-- The root determines the normalized coroot because a finite linear group
contains no nontrivial shear. -/
theorem root_injective : Function.Injective (root (H := H)) := by
  intro a b hab
  have h : (a.reflection * b.reflection : W).val a.root = a.root := by
    change a.reflection.val (b.reflection.val a.root) = _
    rw [hab, reflection_root, map_neg, ← hab, reflection_root, neg_neg]
  have he (x : V) : a.reflection.val x = b.reflection.val x := by
    have heq := fixed_of_fixed_sub hC (a.reflection * b.reflection) x (by
      have hd : (a.reflection * b.reflection : W).val x - x =
          (-(x b.coroot) - (b.reflection.val x) a.coroot) • a.root := by
        change a.reflection.val (b.reflection.val x) - x = _
        rw [reflection_apply, reflection_apply, hab]
        module
      rw [hd, map_smul, h])
    apply a.reflection.val.injective
    change (a.reflection * a.reflection : W).val x = _
    rw [reflection_mul_self]
    exact heq.symm
  apply ReflectionRoot.ext hab
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro x
  rw [map_sub, sub_eq_zero]
  have hh := he x
  rw [reflection_apply, reflection_apply, hab] at hh
  exact smul_left_injective ℂ b.root_ne_zero (sub_right_inj.mp hh)

theorem finite : Finite (ReflectionRoot H) := by
  let : IsLieAbelian H := hC.isLieAbelian
  let f (a : ReflectionRoot H) : Weight ℂ H L :=
    ⟨a.root, ne_bot_of_le_ne_bot a.weightSpace_ne_bot (weightSpace_le_genWeightSpace L _)⟩
  exact Finite.of_injective f fun _ _ h =>
    root_injective hC (LinearMap.coe_injective (congrArg Weight.toFun h))

omit hC [FiniteDimensional ℂ L] in
/-- The normalized reflections generate the group of the Cartan. -/
theorem closure_range : Subgroup.closure (Set.range (reflection (H := H))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨s, hs⟩ ht
  clear ht
  unfold rootReflectionGroup at hs
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨α,h,e,f,he,hf,hef,hα,hs⟩ := hs
    apply Subgroup.subset_closure
    exact ⟨⟨α,h,hα,e,f,he,hf,hef⟩, Subtype.ext (LinearEquiv.ext fun Λ => (hs Λ).symm)⟩
  | one => exact Subgroup.one_mem _
  | mul _ _ _ _ hv hw => exact Subgroup.mul_mem _ hv hw
  | inv _ _ hv => exact Subgroup.inv_mem _ hv

open private rootReflectionGroup_lift from Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof

private theorem pull (w : W) :
    ∃ j : ReflectionRoot H, (∀ Λ : V, w.val Λ i.coroot = Λ j.coroot) ∧
      i.reflection * w = w * j.reflection := by
  let : IsLieAbelian H := hC.isLieAbelian
  obtain ⟨E, T, hE, hT, _⟩ := rootReflectionGroup_lift w
  let β := i.root.comp T.symm.toLinearMap
  have hw : w.val β = i.root := by
    ext y
    rw [hT]
    exact congrArg i.root (T.symm_apply_apply y)
  have hβ : β (T i.coroot) = 2 := by
    change i.root (T.symm (T i.coroot)) = 2
    rw [T.symm_apply_apply, i.two]
  have hbr : ∃ e f : L, e ∈ weightSpace L ⇑β ∧ f ∈ weightSpace L (-⇑β) ∧
      ⁅e,f⁆ = (T i.coroot : L) := by
    obtain ⟨e,f,he,hf,hef⟩ := i.bracket
    rw [mem_weightSpace] at he hf
    refine ⟨E e, E f, ?_, ?_, by rw [← E.map_lie, hef, hE]⟩
    · rw [mem_weightSpace]
      intro y
      obtain ⟨z,rfl⟩ := T.surjective y
      change ⁅(T z : L), E e⁆ = β (T z) • E e
      rw [← hE, ← E.map_lie, ← map_smul, ← hT, hw]
      exact congrArg E (he z)
    · rw [mem_weightSpace]
      intro y
      obtain ⟨z,rfl⟩ := T.surjective y
      change ⁅(T z : L), E f⁆ = -β (T z) • E f
      rw [← hE, ← E.map_lie, ← map_smul, ← hT, hw]
      exact congrArg E (hf z)
  let j : ReflectionRoot H := ⟨β, T i.coroot, hβ, hbr⟩
  refine ⟨j, fun Λ => hT Λ i.coroot, Subtype.ext (LinearEquiv.ext fun Λ => ?_)⟩
  change i.reflection.val (w.val Λ) = w.val (j.reflection.val Λ)
  rw [reflection_apply, reflection_apply, map_sub, map_smul, hT, show w.val j.root = i.root from hw]


/-- The real part of evaluation at the normalized coroot. -/
def wall : Module.Dual ℝ (H →ₗ[ℂ] ℂ) :=
  Complex.reLm.comp ((LinearMap.applyₗ (R := ℂ) i.coroot).restrictScalars ℝ)

omit hC [FiniteDimensional ℂ L] in
private theorem eval_reflection (x : V) : i.reflection.val x i.coroot = -x i.coroot := by
  rw [reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, i.two]
  ring

private theorem reflection_eq_of_wall (c : ℝ) (hc : c ≠ 0) (h : j.wall = c • i.wall) :
    i.reflection = j.reflection := by
  have he (x : V) : x j.coroot = (c : ℂ) * x i.coroot := by
    have hl (y : V) : (y j.coroot).re = c * (y i.coroot).re := LinearMap.congr_fun h y
    apply Complex.ext
    · simpa using hl x
    · simpa using hl (Complex.I • x)
  have hf (x : V) : j.reflection.val x i.coroot = -x i.coroot := by
    apply mul_left_cancel₀ (show (c : ℂ) ≠ 0 by exact_mod_cast hc)
    rw [← he, eval_reflection, he x, mul_neg]
  have hfix (x : V) : (i.reflection * j.reflection : W).val x = x := by
    apply fixed_of_fixed_sub hC
    let y := (i.reflection * j.reflection : W).val x - x
    have hy : y i.coroot = 0 := by
      change i.reflection.val (j.reflection.val x) i.coroot - x i.coroot = 0
      rw [eval_reflection, hf, neg_neg, sub_self]
    have hy' : y j.coroot = 0 := by rw [he, hy, mul_zero]
    change i.reflection.val (j.reflection.val y) = y
    rw [j.reflection_apply, hy', zero_smul, sub_zero, reflection_apply, hy, zero_smul, sub_zero]
  have hm : i.reflection * j.reflection = 1 := Subtype.ext (LinearEquiv.ext hfix)
  exact mul_right_cancel (hm.trans j.reflection_mul_self.symm)

/-- The Cartan integer is obtained by raising a root vector to a primitive vector. -/
theorem exists_int : ∃ k : ℤ, i.root j.coroot = (k : ℂ) := by
  obtain ⟨e, f, he, hf, hef⟩ := j.bracket
  obtain ⟨_, _, heN, _⟩ := hC.exists_reflection_lieEquiv he hf hef j.two
  rw [mem_weightSpace] at he hf
  have ht : IsSl2Triple (j.coroot : L) e f := by
    refine ⟨?_, hef, ?_, ?_⟩
    · intro hz
      have h : j.coroot = 0 := Subtype.ext hz
      exact two_ne_zero (j.two.symm.trans (by simp [h]))
    · have h := he j.coroot
      change ⁅(j.coroot : L),e⁆ = j.root j.coroot • e at h
      simpa only [j.two, two_smul] using h
    · have h := hf j.coroot
      change ⁅(j.coroot : L),f⁆ = -j.root j.coroot • f at h
      simpa only [j.two, neg_smul, two_smul] using h
  have hn : ∃ v ∈ weightSpace L ⇑i.root, v ≠ 0 := by
    simpa [LieSubmodule.eq_bot_iff] using i.weightSpace_ne_bot
  obtain ⟨v,hv,hv₀⟩ := hn
  let E := LieModule.toEnd ℂ L L e
  have hnil : ∃ n : ℕ, (E ^ n) v = 0 := by
    obtain ⟨n,hn⟩ := heN
    exact ⟨n, by rw [show E ^ n = 0 from hn]; rfl⟩
  obtain ⟨m, hm, hm'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv₀ hnil
  rw [mem_weightSpace] at hv
  have hv' : ⁅(j.coroot : L), v⁆ = i.root j.coroot • v := hv j.coroot
  have hp : ht.HasPrimitiveVectorWith ((E ^ m) v) (i.root j.coroot + 2 * (m : ℂ)) := by
    refine ⟨hm, ht.lie_h_pow_toEnd_e hv' m, ?_⟩
    exact (IsSl2Triple.lie_e_pow_toEnd_e (R := ℂ) m).trans hm'
  obtain ⟨k,hk⟩ := hp.exists_nat
  refine ⟨(k : ℤ) - 2 * m, ?_⟩
  push_cast
  exact eq_sub_of_add_eq hk

/-- The root reflections act freely at any parameter whose values on the normalized
coroots have nonzero real part. -/
theorem orbit_injective
    {Λ : V} (hreg : ∀ a : ReflectionRoot H, (Λ a.coroot).re ≠ 0) :
    Function.Injective fun s : W => s.val Λ := by
  have hreal (a b : ReflectionRoot H) : (a.root b.coroot).im = 0 := by
    obtain ⟨k,hk⟩ := a.exists_int b hC
    rw [hk, Complex.intCast_im]
  let : Finite (ReflectionRoot H) := finite hC
  let : MulAction W (H →ₗ[ℂ] ℂ) :=
    { smul := fun s x => s.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have ha : ReflectionArrangement (wall (H := H)) reflection := by
    refine ⟨reflection_mul_self, ?_, ?_, fun i j => reflection_eq_of_wall i j hC, ?_⟩
    · intro a x
      change (a.reflection.val x a.coroot).re = -(x a.coroot).re
      rw [eval_reflection, Complex.neg_re]
    · intro a b x h
      change (x a.coroot).re = 0 at h
      change (a.reflection.val x b.coroot).re = (x b.coroot).re
      rw [reflection_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, h, hreal, zero_mul, mul_zero, sub_zero, sub_zero]
    · intro w a
      obtain ⟨b,hb,he⟩ := pull a hC w
      exact ⟨b, fun x => congrArg Complex.re (hb x), he⟩
  exact ha.orbit_injective (x := Λ) hreg closure_range

end ReflectionRoot
end Langlands.Algebra.HarishChandra
