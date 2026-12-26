import Langlands.Endoscopy.LieKernel.ChangeAdjoint

/-! # Cartan subspaces and discriminants under an automorphism commuting with brackets -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u v

namespace ChangeCartan

section Algebra

variable {F : Type u} [Field F] {L : Type v} [LieRing L] [LieAlgebra F L]

/-- Two quotient maps agree in determinant when the submodules and maps agree. -/
theorem det_mapQ_congr {W W' : Submodule F L} (hW : W = W') {f g : L →ₗ[F] L} (hfg : f = g)
    (hf : W ≤ W.comap f) (hg : W' ≤ W'.comap g) :
    LinearMap.det (W.mapQ W f hf) = LinearMap.det (W'.mapQ W' g hg) := by
  subst hW hfg
  rfl

variable (τ : L ≃ₗ[F] L) (hτ : ∀ y x : L, τ ⁅y, x⁆ = ⁅y, τ x⁆)
include hτ

/-- `ad (τ x) = τ ∘ ad x`. -/
theorem ad_map (x : L) :
    LieAlgebra.ad F L (τ x) = τ.toLinearMap ∘ₗ LieAlgebra.ad F L x := by
  ext y
  simp only [LieAlgebra.ad_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← lie_skew, ← hτ, ← map_neg, lie_skew]

/-- The centralizers of `x` and `τ x` agree. -/
theorem ker_ad_map (x : L) :
    LinearMap.ker (LieAlgebra.ad F L (τ x)) = LinearMap.ker (LieAlgebra.ad F L x) := by
  rw [ad_map τ hτ, LinearEquiv.ker_comp]

/-- `τ` preserves the centralizer of `x`. -/
theorem le_comap_ker (x : L) :
    LinearMap.ker (LieAlgebra.ad F L x) ≤
      (LinearMap.ker (LieAlgebra.ad F L x)).comap τ.toLinearMap := by
  intro v hv
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply] at hv
  rw [Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, LinearEquiv.coe_coe, ← hτ,
    hv, map_zero]

omit hτ in
theorem symm_lie (hτ : ∀ y x : L, τ ⁅y, x⁆ = ⁅y, τ x⁆) (y x : L) :
    τ.symm ⁅y, x⁆ = ⁅y, τ.symm x⁆ := by
  apply τ.injective
  rw [hτ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- `τ` maps the centralizer of `x` onto itself. -/
theorem map_ker (x : L) :
    (LinearMap.ker (LieAlgebra.ad F L x)).map τ.toLinearMap =
      LinearMap.ker (LieAlgebra.ad F L x) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (le_comap_ker τ hτ x)) fun v hv => ?_
  refine ⟨τ.symm v, le_comap_ker τ.symm (symm_lie τ hτ) x hv, ?_⟩
  simp

/-- The restriction of `τ` to the centralizer of `x`. -/
def restrictEquiv (x : L) :
    LinearMap.ker (LieAlgebra.ad F L x) ≃ₗ[F] LinearMap.ker (LieAlgebra.ad F L x) :=
  τ.ofSubmodules _ _ (map_ker τ hτ x)

theorem restrictEquiv_apply (x : L) (v : LinearMap.ker (LieAlgebra.ad F L x)) :
    (restrictEquiv τ hτ x v : L) = τ v := rfl

/-- The discriminant transforms by the determinant of `τ` modulo the centralizer. -/
theorem lieDiscriminant_map (x : L) :
    lieDiscriminant F (τ x) =
      LinearMap.det ((LinearMap.ker (LieAlgebra.ad F L x)).mapQ _ τ.toLinearMap
        (le_comap_ker τ hτ x)) * lieDiscriminant F x := by
  have hcomp : LinearMap.ker (LieAlgebra.ad F L x) ≤
      (LinearMap.ker (LieAlgebra.ad F L x)).comap
        (τ.toLinearMap ∘ₗ LieAlgebra.ad F L x) := by
    rw [← ad_map τ hτ, ← ker_ad_map τ hτ x]
    intro v hv
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hv]
    exact Submodule.zero_mem _
  simp only [lieDiscriminant]
  rw [det_mapQ_congr (ker_ad_map τ hτ x) (ad_map τ hτ x) _ hcomp,
    ← LinearMap.det_comp, ← Submodule.mapQ_comp]

/-- The determinant of `τ` is the product of its determinants on the centralizer and
modulo it. -/
theorem det_eq_mul [FiniteDimensional F L] (x : L) :
    (LinearEquiv.det τ : F) =
      (LinearEquiv.det (restrictEquiv τ hτ x) : F) *
        LinearMap.det ((LinearMap.ker (LieAlgebra.ad F L x)).mapQ _ τ.toLinearMap
          (le_comap_ker τ hτ x)) := by
  rw [LinearEquiv.coe_det, LinearEquiv.coe_det,
    LinearMap.det_eq_det_mul_det _ τ.toLinearMap (le_comap_ker τ hτ x)]
  rfl

/-- The determinant of `τ` modulo the centralizer of `x` is nonzero. -/
theorem det_mapQ_ne_zero [FiniteDimensional F L] (x : L) :
    LinearMap.det ((LinearMap.ker (LieAlgebra.ad F L x)).mapQ _ τ.toLinearMap
      (le_comap_ker τ hτ x)) ≠ 0 := by
  have h := (LinearEquiv.det τ).ne_zero
  rw [det_eq_mul τ hτ x] at h
  exact right_ne_zero_of_mul h

end Algebra

section Factor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {L : Type v} [LieRing L] [LieAlgebra F L]

/-- The square-root discriminant factor transforms by the square root of the absolute
determinant of `τ` modulo the centralizer. -/
theorem lieDiscriminantFactor_map (τ : L ≃ₗ[F] L) (hτ : ∀ y x : L, τ ⁅y, x⁆ = ⁅y, τ x⁆)
    (x : L) :
    lieDiscriminantFactor F (τ x) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (LinearMap.det ((LinearMap.ker (LieAlgebra.ad F L x)).mapQ _ τ.toLinearMap
          (le_comap_ker τ hτ x)))) * lieDiscriminantFactor F x := by
  simp only [lieDiscriminantFactor]
  rw [lieDiscriminant_map τ hτ x, map_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _)]

/-- The factor identity: the square-root absolute determinant of `τ` on the centralizer
times the discriminant factor at `τ x` is the square-root absolute determinant of `τ`
times the discriminant factor at `x`. -/
theorem factor_identity [FiniteDimensional F L] (τ : L ≃ₗ[F] L)
    (hτ : ∀ y x : L, τ ⁅y, x⁆ = ⁅y, τ x⁆) (x : L) :
    Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (LinearEquiv.det (restrictEquiv τ hτ x) : F)) * lieDiscriminantFactor F (τ x) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F)) *
        lieDiscriminantFactor F x := by
  rw [lieDiscriminantFactor_map τ hτ x, det_eq_mul τ hτ x, map_mul,
    Real.sqrt_mul (AbsoluteValue.nonneg _ _), mul_assoc]

/-- The square-root absolute determinant of an automorphism is positive. -/
theorem sqrt_det_pos {W : Type v} [AddCommGroup W] [Module F W] (e : W ≃ₗ[F] W) :
    0 < Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det e : F)) :=
  Real.sqrt_pos.mpr (AbsoluteValue.pos _ (LinearEquiv.det e).ne_zero)

end Factor

section Group

open scoped Instances

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An automorphism commuting with the rational adjoint action commutes with brackets
from the left. -/
theorem map_lie {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (y x : Space G) :
    τ ⁅y, x⁆ = ⁅y, τ x⁆ := by
  have := (ChangeAdjoint.reduced_dense hG).1
  exact ChangeAdjoint.map_lie (ChangeAdjoint.reduced_dense hG).2 (τ := τ.toLinearMap) hτ y x

/-- The Cartan subspaces of `x` and `τ x` agree. -/
theorem cartan_map {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (x : Space G) :
    Cartan G (τ x) = Cartan G x :=
  ker_ad_map τ (map_lie hG τ hτ) x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rational stabilizers of `x` and `τ x` agree. -/
theorem torus_map {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (x : Space G) :
    torus G (τ x) = torus G x := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, ← hτ]
  exact τ.injective.eq_iff

/-- Regularity is preserved by an automorphism commuting with the rational adjoint action. -/
theorem regular_map {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {x : Space G}
    (hx : Regular G x) : Regular G (τ x) := by
  have := (ChangeAdjoint.reduced_dense hG).1
  have hlie := map_lie hG τ hτ
  have : FiniteDimensional F (Space G) := inferInstance
  obtain ⟨hd, S, t, ht, hrep⟩ := hx
  refine ⟨?_, S, t, ht, ?_⟩
  · rw [lieDiscriminant_map τ hlie x]
    exact mul_ne_zero (det_mapQ_ne_zero τ hlie x) hd
  · rw [ChangeAdjoint.elementCentralizer_map (ChangeAdjoint.reduced_dense hG).2 τ hτ x]
    exact hrep

end Group

end ChangeCartan

end Langlands.Endoscopy.LieKernel
