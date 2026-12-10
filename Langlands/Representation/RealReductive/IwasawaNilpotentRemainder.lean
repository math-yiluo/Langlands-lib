import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.InnerType
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Uniform contraction of the nilpotent factor in Iwasawa coordinates -/

noncomputable section

open Filter NormedSpace Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

private def nilpotentCoordinate (g : G) : 𝔫 :=
  (d.homeomorph.symm g).2.1

/-- The left nilpotent factor obtained by moving the `A` factor of `exp(-X) * g` to its right. -/
def iwasawaNilpotentRemainder (X : d.split) (g : G) : G :=
  let a := R.exp ((d.projection g - X : d.split) : R.lieAlgebra)
  a * R.exp (d.nilpotentCoordinate g : R.lieAlgebra) * a⁻¹

theorem exp_neg_mul_eq_nilpotentRemainder (X : d.split) (g : G) :
    R.exp (-(X : R.lieAlgebra)) * g =
      d.iwasawaNilpotentRemainder X g *
        R.exp ((d.projection g - X : d.split) : R.lieAlgebra) *
        ((d.homeomorph.symm g).2.2 : G) := by
  have hg := congrFun d.homeomorph_eq_iwasawaMap (d.homeomorph.symm g)
  rw [d.homeomorph.apply_symm_apply] at hg
  change g = R.exp (d.projection g : R.lieAlgebra) *
    R.exp (d.nilpotentCoordinate g : R.lieAlgebra) * ((d.homeomorph.symm g).2.2 : G) at hg
  have hcomm : Commute (((-X : d.split) : R.lieAlgebra) : 𝔸)
      ((d.projection g : R.lieAlgebra) : 𝔸) :=
    sub_eq_zero.mp (congrArg (fun W : d.split => ((W : R.lieAlgebra) : 𝔸))
      (d.isMaximalAbelian.prop.2.trivial (-X) (d.projection g)))
  have ha : R.exp (-(X : R.lieAlgebra)) * R.exp (d.projection g : R.lieAlgebra) =
      R.exp ((d.projection g - X : d.split) : R.lieAlgebra) := by
    simpa only [sub_eq_neg_add, AddMemClass.coe_add, NegMemClass.coe_neg] using
      (R.exp_add_of_commute hcomm).symm
  calc
    R.exp (-(X : R.lieAlgebra)) * g =
        R.exp (-(X : R.lieAlgebra)) * (R.exp (d.projection g : R.lieAlgebra) *
          R.exp (d.nilpotentCoordinate g : R.lieAlgebra) * ((d.homeomorph.symm g).2.2 : G)) :=
      congrArg (R.exp (-(X : R.lieAlgebra)) * ·) hg
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ha, iwasawaNilpotentRemainder]
      group

private theorem adjoint_exp_eigen {H Y : R.lieAlgebra} {a : ℝ} (h : ⁅H, Y⁆ = a • Y) :
    R.adjoint (R.exp H) Y = Real.exp a • Y := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hb : (H : 𝔸) * (Y : 𝔸) - (Y : 𝔸) * (H : 𝔸) = a • (Y : 𝔸) :=
    congrArg Subtype.val h
  have hscalar (Z : 𝔸) (r : ℝ) : Z * algebraMap ℝ 𝔸 r = r • Z :=
    (Algebra.commute_algebraMap_right r Z).eq.trans (Algebra.smul_def r Z).symm
  have hs : SemiconjBy (Y : 𝔸) ((H : 𝔸) + algebraMap ℝ 𝔸 a) (H : 𝔸) := by
    change (Y : 𝔸) * ((H : 𝔸) + algebraMap ℝ 𝔸 a) = (H : 𝔸) * (Y : 𝔸)
    rw [mul_add, hscalar, add_comm, ← sub_eq_iff_eq_add.mp hb]
  have he := hs.exp_right
  change (Y : 𝔸) * NormedSpace.exp ((H : 𝔸) + algebraMap ℝ 𝔸 a) =
    NormedSpace.exp (H : 𝔸) * (Y : 𝔸) at he
  rw [exp_add_of_commute' (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.map_exp (algebraMap ℝ 𝔸) (continuous_algebraMap ℝ 𝔸),
    ← Real.exp_eq_exp_ℝ, ← mul_assoc, hscalar] at he
  apply Subtype.ext
  rw [R.coe_adjoint_apply, SetLike.val_smul, R.coe_toUnits_exp, ← he, smul_mul_assoc, mul_assoc,
    ← R.coe_toUnits_exp, Units.mul_inv, mul_one]

theorem eventually_iwasawaNilpotentRemainder_mem {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    {l : Filter d.split} (hα : ∀ i, Tendsto (α i) l atTop)
    {S : Set G} (hS : IsCompact S) {U : Set G} (hU : U ∈ 𝓝 1) :
    ∀ᶠ X in l, ∀ g ∈ S, d.iwasawaNilpotentRemainder X g ∈ U := by
  let f (z : (Fin n → ℝ) × G) : R.lieAlgebra :=
    ∑ i, (z.1 i * (Real.exp (α i (d.projection z.2)) * b.repr (d.nilpotentCoordinate z.2) i)) •
      (b i : R.lieAlgebra)
  have hN : Continuous d.nilpotentCoordinate :=
    continuous_fst.comp (continuous_snd.comp d.homeomorph.symm.continuous)
  have hf : Continuous f := by
    apply continuous_finsetSum _ fun i _ => ?_
    exact (((continuous_apply i).comp continuous_fst).mul
      ((((α i).continuous_of_finiteDimensional.comp
        (d.continuous_projection.comp continuous_snd)).rexp).mul
        ((b.coord i).continuous_of_finiteDimensional.comp (hN.comp continuous_snd)))).smul
          continuous_const
  have hfzero (g : G) : f (0, g) = 0 := by simp [f]
  let t (X : d.split) (i : Fin n) := Real.exp (-α i X)
  have ht : Tendsto t l (𝓝 0) := tendsto_pi_nhds.mpr fun i =>
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hα i))
  have hrep (X : d.split) (g : G) :
      R.exp (f (t X, g)) = d.iwasawaNilpotentRemainder X g := by
    let A := d.projection g - X
    let a := R.exp (A : R.lieAlgebra)
    have hsum : (∑ i, b.repr (d.nilpotentCoordinate g) i • (b i : R.lieAlgebra)) =
        (d.nilpotentCoordinate g : R.lieAlgebra) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg (Submodule.subtype 𝔫 : 𝔫 → R.lieAlgebra)
          (b.sum_repr (d.nilpotentCoordinate g))
    have had : R.adjoint a (d.nilpotentCoordinate g : R.lieAlgebra) = f (t X, g) := by
      conv_lhs => rw [← hsum]
      simp only [map_sum, map_smul, a, adjoint_exp_eigen (hroot _ _), smul_smul, f]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [show α i A = α i (d.projection g) + -α i X by simp [A, sub_eq_add_neg],
        Real.exp_add]
      simp only [t]
      ring
    rw [← had, RealReductiveGroup.exp_adjoint_eq]
    rfl
  have hnear (g : G) : ∀ᶠ z : (Fin n → ℝ) × G in 𝓝 (0, g), R.exp (f z) ∈ U := by
    have h := (R.continuous_exp.comp hf).continuousAt (x := (0, g)).tendsto
    rw [Function.comp_apply, hfzero, R.exp_zero] at h
    exact h hU
  have hg := hS.eventually_forall_of_forall_eventually (x₀ := (0 : Fin n → ℝ))
    (P := fun t g => R.exp (f (t, g)) ∈ U) (fun g _ => hnear g)
  filter_upwards [ht hg] with X hX g hgS
  rw [← hrep]
  exact hX g hgS

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
