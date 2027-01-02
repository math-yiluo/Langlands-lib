import Langlands.Representation.RealReductive.CompactCartanRegularOrbit
import Langlands.Representation.RealReductive.CartanCharacterPullback
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.RegularCartanOrbitProjection
import Langlands.Representation.RealReductive.CartanConjugationParameters

/-! # A chamber test for the action of a real Cartan normalizer -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Algebra.HarishChandra Langlands.LinearAlgebra.FiniteHyperplaneSegment
open scoped Classical
set_option maxHeartbeats 1800000

namespace Langlands.Algebra.HarishChandra.ReflectionRoot
open private pull fixed_of_fixed_sub reflection_root from Langlands.Algebra.HarishChandra.RegularReflectionOrbit
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
local notation "V" => H →ₗ[ℂ] ℂ
local notation "W" => rootReflectionGroup H

/-- Evaluation on a root as a wall on the real dual of the parameter space. -/
def rootWall (i : ReflectionRoot H) : Module.Dual ℝ (Module.Dual ℝ (H →ₗ[ℂ] ℂ)) :=
  LinearMap.applyₗ (R := ℝ) i.root

variable [FiniteDimensional ℂ L] (hC : IsSplitCartan H)
include hC

private theorem reflection_eq_of_rootWall (i j : ReflectionRoot H) (c : ℝ)
    (hc : c ≠ 0) (h : j.rootWall = c • i.rootWall) : i.reflection = j.reflection := by
  have hj : j.root = (c : ℂ) • i.root := by
    rw [Complex.coe_smul]
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro x
    rw [map_sub,map_smul,sub_eq_zero]
    exact LinearMap.congr_fun h x
  have hneg : j.reflection.val i.root = -i.root := by
    apply smul_right_injective (V) (show (c : ℂ) ≠ 0 by exact_mod_cast hc)
    change (c : ℂ) • j.reflection.val i.root = (c : ℂ) • (-i.root)
    rw [← map_smul,smul_neg,← hj,reflection_root]
  have hfix : (i.reflection * j.reflection : W).val i.root = i.root := by
    change i.reflection.val (j.reflection.val i.root) = i.root
    rw [hneg,map_neg,reflection_root,neg_neg]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have he := fixed_of_fixed_sub hC (i.reflection * j.reflection) x (by
    have hd : (i.reflection * j.reflection : W).val x - x =
        (-(x j.coroot * (c : ℂ)) - (j.reflection.val x) i.coroot) • i.root := by
      change i.reflection.val (j.reflection.val x) - x = _
      rw [reflection_apply,reflection_apply,hj]
      module
    rw [hd,map_smul,hfix])
  apply i.reflection.val.injective
  change (i.reflection * i.reflection : W).val x = _
  rw [reflection_mul_self]
  exact he.symm

private theorem pull_root (w : W) (i : ReflectionRoot H) :
    ∃ j : ReflectionRoot H, (w⁻¹ : W).val i.root = j.root ∧ i.reflection * w = w * j.reflection := by
  obtain ⟨j,hj,he⟩ := pull i hC w
  have hu : w.val ((w⁻¹ : W).val i.root) = i.root := by
    change (w * w⁻¹ : W).val i.root = _
    rw [mul_inv_cancel]; rfl
  have h2 := hj ((w⁻¹ : W).val i.root)
  rw [hu,i.two] at h2
  have hm := congrArg (fun v : W => v.val ((w⁻¹ : W).val i.root)) he
  change i.reflection.val (w.val ((w⁻¹ : W).val i.root)) =
    w.val (j.reflection.val ((w⁻¹ : W).val i.root)) at hm
  rw [hu,reflection_root,reflection_apply,← h2,map_sub,hu,map_smul] at hm
  have hw : w.val j.root = i.root := by
    apply smul_right_injective (V) (two_ne_zero : (2 : ℂ) ≠ 0)
    change (2 : ℂ) • w.val j.root = (2 : ℂ) • i.root
    have hh := congrArg (i.root - ·) hm
    change i.root - -i.root = i.root - (i.root - (2 : ℂ) • w.val j.root) at hh
    rw [sub_sub_cancel] at hh
    rw [← hh,two_smul]
    abel
  exact ⟨j,w.val.injective (hu.trans hw.symm),he⟩

/-- No nonidentity element preserves the strict signs of all roots. -/
theorem eq_one_of_root_signs (w : W) (x : Module.Dual ℝ (H →ₗ[ℂ] ℂ))
    (hx : ∀ i : ReflectionRoot H, 0 < x i.root * x (w.val i.root)) : w = 1 := by
  let : Finite (ReflectionRoot H) := finite hC
  let : MulAction W (Module.Dual ℝ (H →ₗ[ℂ] ℂ)) :=
    { smul := fun u y => y.comp ((u⁻¹ : W).val.toLinearMap.restrictScalars ℝ)
      one_smul := fun y => by
        ext z
        change y (((1 : W)⁻¹ : W).val z) = y z
        rw [inv_one]; rfl
      mul_smul := fun u v y => by
        ext z
        change y (((u * v)⁻¹ : W).val z) = y ((v⁻¹ : W).val ((u⁻¹ : W).val z))
        rw [mul_inv_rev]; rfl }
  have ha : ReflectionArrangement (rootWall (H := H)) reflection := by
    refine ⟨reflection_mul_self,?_,?_,reflection_eq_of_rootWall hC,?_⟩
    · intro i y
      change y ((i.reflection⁻¹ : W).val i.root) = -y i.root
      rw [inv_eq_of_mul_eq_one_right i.reflection_mul_self,reflection_root,map_neg]
    · intro i j y hy
      change y i.root = 0 at hy
      change y ((i.reflection⁻¹ : W).val j.root) = y j.root
      obtain ⟨k,hk⟩ := j.exists_int i hC
      rw [inv_eq_of_mul_eq_one_right i.reflection_mul_self,reflection_apply,hk,
        Int.cast_smul_eq_zsmul,map_sub,map_zsmul,hy,smul_zero,sub_zero]
    · intro u i
      obtain ⟨j,hj,he⟩ := pull_root hC u i
      exact ⟨j,fun y => congrArg y hj,he⟩
  apply inv_eq_one.mp
  apply ha.eq_one_of_sameChamber (x := x) (fun i => left_ne_zero_of_mul (hx i).ne')
    (by rw [closure_range]; trivial)
  intro i
  change 0 < x i.root * x (((w⁻¹)⁻¹ : W).val i.root)
  rw [inv_inv]
  exact hx i

end Langlands.Algebra.HarishChandra.ReflectionRoot

namespace Langlands.RealReductive.RealReductiveGroup
open Langlands.LinearLieGroup
open scoped Langlands.RealReductive ContDiff Manifold TensorProduct
open private exists_root_of_reflectionRoot extendOrbitForm from
  Langlands.Representation.RealReductive.CompactCartanRegularOrbit
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {g : G}

private theorem exists_linear_eq_of_finite {J E V : Type*} [Finite J]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (f : J → E →ₗ[ℝ] V) (d : E →ₗ[ℝ] V) (he : ∀ a, ∃ j, f j a = d a) : ∃ j, f j = d := by
  by_contra! hne
  obtain ⟨a,ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun j => LinearMap.ker (f j - d)) (fun j => by
      rw [Ne,LinearMap.ker_eq_top,sub_eq_zero]; exact hne j)
  obtain ⟨j,hj⟩ := he a
  exact ha j (by rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]; exact hj)

/-- A real normalizer in a group of inner type which keeps every root in
its open half-space for one linear ordering acts trivially on the Cartan. -/
theorem adjoint_eq_of_root_signs (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (hg : R.conjSubalgebra g h = h) (x : Module.Dual ℝ (h →ₗ[ℝ] ℂ))
    (hs : ∀ α, R.IsCartanRoot h α →
      0 < x α * x (α.comp (R.cartanConjLieEquiv hg).toLinearEquiv.toLinearMap)) (Y : h) :
    R.adjoint g (Y : R.lieAlgebra) = Y := by
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  let : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
  let : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
  let W := rootReflectionGroup (R.cartanSliceSubalgebra h)
  have hC := R.isSplitCartan_cartanSliceSubalgebra h hh
  let : Finite W := hC.finite_rootReflectionGroup
  let E := extendOrbitForm R h
  let D : (h →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (h →ₗ[ℝ] ℂ) :=
    (R.cartanConjLieEquiv hg).symm.toLinearEquiv.arrowCongr (LinearEquiv.refl ℝ ℂ)
  let f (w : W) := (w.val.toLinearMap.restrictScalars ℝ).comp (E.toLinearMap.restrictScalars ℝ)
  let d := (E.toLinearMap.restrictScalars ℝ).comp D.toLinearMap
  have he (a : h →ₗ[ℝ] ℂ) : ∃ w : W, f w a = d a := by
    apply (R.cartanSliceParameterCharacter_eq_iff hh (R.cartanSliceForm h a)
      (R.cartanSliceForm h (D a))).mp
    have ha : R.RepresentsCartanCharacter hh (R.cartanSliceParameterCharacter hh
        (R.cartanSliceForm h a)) a := rfl
    exact (RepresentsCartanCharacter.conj hI hh hg ha).symm
  obtain ⟨w,hw⟩ := exists_linear_eq_of_finite f d he
  have hv (a : h →ₗ[ℝ] ℂ) : w.val (E a) = E (D a) := LinearMap.congr_fun hw a
  let y := x.comp (E.symm.toLinearMap.restrictScalars ℝ)
  have hy (a : h →ₗ[ℝ] ℂ) : y (E a) = x a := congrArg x (E.symm_apply_apply a)
  have h1 : w = 1 := by
    apply ReflectionRoot.eq_one_of_root_signs hC w y
    intro i
    obtain ⟨α,ha,hi⟩ := exists_root_of_reflectionRoot R i
    change i.root = E α at hi
    rw [hi,hv,hy,hy]
    exact hs α ha
  have hD (a : h →ₗ[ℝ] ℂ) : a = D a := E.injective (by rw [← hv,h1]; rfl)
  have ht : R.cartanConjLieEquiv hg Y = Y := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro l
    rw [map_sub,sub_eq_zero]
    apply Complex.ofReal_injective
    exact (LinearMap.congr_fun (hD (Complex.ofRealCLM.toLinearMap.comp l)) Y).symm
  exact (R.coe_cartanConjLieEquiv hg Y).symm.trans (congrArg Subtype.val ht)

end Langlands.RealReductive.RealReductiveGroup
