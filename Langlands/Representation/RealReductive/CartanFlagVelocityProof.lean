import Langlands.Representation.RealReductive.CartanFlagVelocityStatement
import Langlands.Representation.RealReductive.ComplexifiedPositiveAdjointForm
import Langlands.Representation.RealReductive.CartanTraceForm

/-! # Infinitesimal flag coordinates in a Cartan root basis -/

open Module Langlands.LinearAlgebra.WeightedBasis Langlands.Algebra
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

namespace RealReductiveGroup.CartanRootFrame

variable (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ))
local notation "L" => R.complexLieAlgebra
local notation "w" => f ∘ B.root
local notation "ι" => Fin (finrank ℂ L)

private theorem eval_witness (i : ι) (hi : (w) i ≠ 0) : ∃ Y : h, B.root i Y ≠ 0 := by
  by_contra! hz
  exact hi (by simp [show B.root i = 0 from LinearMap.ext hz])

private theorem nonnegative (hh : R.IsCartanSubalgebra h) (x : L)
    (hx : ∀ y ∈ R.cartanRootSpace h 0, ⁅x, y⁆ ∈ Fge B.b w 0) : x ∈ Fge B.b w 0 := by
  classical
  intro i hi
  obtain ⟨Y,hY⟩ := B.eval_witness f i (ne_of_lt (lt_of_not_ge hi))
  let y : L := (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)
  have hy : y ∈ R.cartanRootSpace h 0 := by
    rw [R.mem_cartanRootSpace]
    intro W
    have hb : ⁅(W : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan hh W.2 Y.2).eq)
    simp [y, LieAlgebra.ExtendScalars.bracket_tmul, hb]
  have e : (B.b.coord i).comp (LieAlgebra.ad ℂ L y) = B.root i Y • B.b.coord i := by
    apply B.b.ext
    intro j
    change B.b.repr ⁅y, B.b j⁆ i = B.root i Y * B.b.repr (B.b j) i
    rw [show ⁅y, B.b j⁆ = B.root j Y • B.b j from (R.mem_cartanRootSpace h).mp (B.mem j) Y,
      map_smul, Finsupp.smul_apply, smul_eq_mul, B.b.repr_self, Finsupp.single_apply]
    split <;> simp_all only [mul_zero, mul_one]
  have ex : B.b.repr ⁅y, x⁆ i = B.root i Y * B.b.repr x i := LinearMap.congr_fun e x
  have hz := hx y hy i hi
  rw [← lie_skew, map_neg, Finsupp.neg_apply, neg_eq_zero, ex] at hz
  exact (mul_eq_zero.mp hz).resolve_left hY

private theorem lift_strict (hh : R.IsCartanSubalgebra h) (D : Module.End ℂ L)
    (hd : ∀ x y, D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆)
    (hz : ∀ z ∈ LieAlgebra.center ℂ L, D z = 0)
    (hs : ∀ i, D (B.b i) ∈ Fgt B.b w ((w) i)) :
    ∃ x ∈ Fgt B.b w 0, LieAlgebra.ad ℂ L x = D := by
  classical
  obtain ⟨u,v,he⟩ := R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm.exists_eq_ad_of_complex_derivation
    D hd (fun z hz' => hz _ (by
      apply (LieModule.mem_maxTrivSubmodule ℂ L L _).mpr
      exact IsPositiveAdjointForm.lie_one_tmul_of_mem_center hz'))
  let x : L := (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v
  have hx : x ∈ Fge B.b w 0 := by
    apply B.nonnegative f hh
    intro y hy
    rw [show ⁅x,y⁆ = D y from (he y).symm]
    rw [B.space] at hy
    refine map_mem_of_basis B.b D (fun i hi => ?_) hy
    exact supp_mono B.b (fun j hj => le_of_lt (by simpa only [Function.comp_apply, hi, map_zero]
      using hj)) (hs i)
  let t := projEq B.b w 0 x
  have ht : t ∈ Wt B.b w 0 := proj_mem_supp _ _ _
  have hxt : x - t ∈ Fgt B.b w 0 := by
    intro i hi
    have hi' : (w) i ≤ 0 := le_of_not_gt hi
    rw [map_sub, Finsupp.sub_apply, show t = projEq B.b w 0 x from rfl, repr_proj]
    split_ifs with h0
    · exact sub_self _
    · rw [hx i (not_le.mpr (lt_of_le_of_ne hi' h0)), sub_zero]
  refine ⟨x - t,hxt,B.b.ext fun j => ?_⟩
  have hp := (B.graded f).lie_mem_fgt_left hxt
    (basis_mem_supp B.b (le_refl ((w) j)) : B.b j ∈ Fge B.b w ((w) j))
  have hw := (B.graded f).lie_mem_wt ht (basis_mem_supp B.b rfl : B.b j ∈ Wt B.b w ((w) j))
  rw [zero_add] at hp hw
  have htg : ⁅t,B.b j⁆ ∈ Fgt B.b w ((w) j) := by
    have hsub := sub_mem (hs j) hp
    rw [he, sub_lie] at hsub
    change ⁅x,B.b j⁆ - (⁅x,B.b j⁆ - ⁅t,B.b j⁆) ∈ _ at hsub
    rwa [sub_sub_cancel] at hsub
  have ht0 := projEq_eq_zero B.b w htg
  rw [projEq_eq_self B.b w hw] at ht0
  rw [LieAlgebra.ad_apply, sub_lie, ht0, sub_zero, he]

private theorem extract_coordinate :
    ∃ q : Module.End ℂ L →ₗ[ℂ] L, ∀ T : Module.End ℂ L,
      (∀ i, T (B.b i) - B.b i ∈ Fgt B.b w ((w) i)) →
      ∀ j, 0 < (w) j → q (T * LieAlgebra.ad ℂ L (B.b j)) - B.b j ∈ Fgt B.b w ((w) j) := by
  classical
  have hy : ∀ i, ∃ Y : h, 0 < (w) i → B.root i Y ≠ 0 := by
    intro i
    by_cases hi : 0 < (w) i
    · obtain ⟨Y,hY⟩ := B.eval_witness f i hi.ne'
      exact ⟨Y,fun _ => hY⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose y hy using hy
  let Y (i : ι) : L := (1 : ℂ) ⊗ₜ[ℝ] (y i : R.lieAlgebra)
  let q : Module.End ℂ L →ₗ[ℂ] L := B.b.equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun i => (-B.root i (y i))⁻¹ • (B.b.coord i).comp (LinearMap.applyₗ (Y i)))
  have hq (D : Module.End ℂ L) (i : ι) : B.b.repr (q D) i =
      (-B.root i (y i))⁻¹ * B.b.repr (D (Y i)) i := by
    rw [← Basis.equivFun_apply]
    dsimp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨q,?_⟩
  intro T hT j hj i hi
  have ht := hT j i hi
  rw [map_sub, Finsupp.sub_apply, sub_eq_zero] at ht
  rw [map_sub, Finsupp.sub_apply, hq, Module.End.mul_apply, LieAlgebra.ad_apply,
    ← lie_skew, show ⁅Y i,B.b j⁆ = B.root j (y i) • B.b j from
      (R.mem_cartanRootSpace h).mp (B.mem j) (y i), ← neg_smul, map_smul,
    map_smul, Finsupp.smul_apply, smul_eq_mul, ht, B.b.repr_self, Finsupp.single_apply]
  split_ifs with he
  · subst i
    rw [mul_one, inv_mul_cancel₀ (neg_ne_zero.mpr (hy j hj)), sub_self]
  · simp

private theorem selected_det (J : Module.End ℂ L)
    (hJ : ∀ i, 0 < (w) i → J (B.b i) - B.b i ∈ Fgt B.b w ((w) i)) :
    LinearMap.det (1 + (J - 1) * proj B.b (fun i => 0 < (w) i)) = 1 := by
  classical
  let T := 1 + (J - 1) * proj B.b (fun i => 0 < (w) i)
  have ht (i) : T (B.b i) - B.b i ∈ Fgt B.b w ((w) i) := by
    dsimp only [T]
    rw [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, proj_basis]
    split_ifs with hi
    · simpa only [LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel_left] using hJ i hi
    · simp
  have hu : IsUpper B.b w T := by
    intro j
    have hj : T (B.b j) - B.b j ∈ Fge B.b w ((w) j) :=
      supp_mono B.b (fun _ hi => le_of_lt hi) (ht j)
    simpa using add_mem hj (basis_mem_supp B.b (p := fun i => (w) j ≤ (w) i) (le_refl ((w) j)))
  have hg : gr B.b w T = 1 := by
    apply B.b.ext
    intro j
    have hj := projEq_eq_zero B.b w (ht j)
    rw [map_sub, projEq_eq_self B.b w (basis_mem_supp B.b rfl : B.b j ∈ Wt B.b w ((w) j))] at hj
    rw [gr_basis, sub_eq_zero.mp hj, Module.End.one_apply]
  exact hu.det_gr.symm.trans (by rw [hg, map_one])

end RealReductiveGroup.CartanRootFrame

/-- Read off the infinitesimal unipotent directions in linear coordinates. -/
theorem cartanFlagVelocity (R : RealReductiveGroup A G) : CartanFlagVelocityStatement R := by
  intro h hh B f
  refine ⟨B.nonnegative f hh, B.lift_strict f hh, ?_⟩
  obtain ⟨q,hq⟩ := B.extract_coordinate f
  refine ⟨q,fun T hT => ?_⟩
  exact ⟨hq T hT, B.selected_det f _ (hq T hT)⟩

end Langlands.RealReductive
