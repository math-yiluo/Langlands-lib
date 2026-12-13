import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionCharacter

/-!
# Filtering coinduction by central operators

The center projection controls every parabolic Lie intertwiner out of an
ambient module. A central element of target value one can therefore lower
a filtration by a step whose scalar character differs from the target.
-/

noncomputable section

namespace Langlands.RealReductive.VoganThetaParabolic

open Langlands.Algebra Langlands.Algebra.HarishChandra
open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (Q : VoganThetaParabolic R)

local notation "L" => RealReductiveGroup.complexLieAlgebra R
local notation "Z" => R.envelopingCenter

variable {W : Type w} [AddCommGroup W] [Module ℂ W]
  (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)

/-- A central element of value one at `χ` takes every parabolic Lie map
into `S` down to `T` by precomposition with its action on the source. -/
def CoinductionCenterLowers (S T : Submodule ℂ W) : Prop :=
  ∃ z : Z, χ z = 1 ∧ ∀ (C : ModuleRep.{v, u, w'} Q.intermediatePair)
    (f : C.Space →ₗ[ℂ] W), (∀ X x, f (C.lieAction (Q.coinductionMap.lieHom X) x) = π X (f x)) →
      (∀ x, f x ∈ S) → ∀ x, f (lift ℂ C.lieAction z.val x) ∈ T

variable {Q π χ} {S T U : Submodule ℂ W}

theorem CoinductionCenterLowers.refl (Q : VoganThetaParabolic R)
    (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (S : Submodule ℂ W) :
    CoinductionCenterLowers.{u,v,w,w'} Q π χ S S := by
  exact ⟨1, map_one χ, fun _ _ _ h x => h _⟩

theorem CoinductionCenterLowers.trans (hST : CoinductionCenterLowers.{u,v,w,w'} Q π χ S T)
    (hTU : CoinductionCenterLowers.{u,v,w,w'} Q π χ T U) :
    CoinductionCenterLowers.{u,v,w,w'} Q π χ S U := by
  obtain ⟨z, hz, h⟩ := hST
  obtain ⟨y, hy, g⟩ := hTU
  refine ⟨z * y, by rw [map_mul, hz, hy, one_mul], ?_⟩
  intro C f hf hS x
  let D := lift ℂ C.lieAction
  have hcomm (X : Q.lie) : D z.val * C.lieAction (Q.coinductionMap.lieHom X) =
      C.lieAction (Q.coinductionMap.lieHom X) * D z.val := by
    have he := congrArg D (Subalgebra.mem_center_iff.mp z.property
      (ι ℂ (Q.coinductionMap.lieHom X))).symm
    simpa only [D, map_mul, lift_ι_apply] using he
  have hInt : ∀ X a, (f.comp (D z.val)) (C.lieAction (Q.coinductionMap.lieHom X) a) =
      π X ((f.comp (D z.val)) a) := by
    intro X a
    change f ((D z.val * C.lieAction (Q.coinductionMap.lieHom X)) a) = π X (f (D z.val a))
    rw [hcomm, Module.End.mul_apply, hf]
  change f (D (z.val * y.val) x) ∈ U
  rw [map_mul, Module.End.mul_apply]
  exact g C (f.comp (D z.val)) hInt (h C f hf hS) x

private theorem center_separates (χ ψ : R.envelopingCenter →ₐ[ℂ] ℂ) (hne : χ ≠ ψ) :
    ∃ z : Z, χ z = 1 ∧ ψ z = 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne
  refine ⟨(χ y - ψ y)⁻¹ • (y - algebraMap ℂ Z (ψ y)), ?_, ?_⟩
  · rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, smul_eq_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hy)]
  · rw [map_smul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self, smul_zero]

variable (Q) (p : R.envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter)
  (hp : ∀ z : R.envelopingCenter, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
    generatorRightIdeal Q.ambientNilradical)
  {V : Type w''} [AddCommGroup V] [Module ℂ V]
  (ξ : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ V) (ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ)

include hp in
theorem center_apply_of_parabolic_lie_map (C : ModuleRep.{v, u, w'} Q.intermediatePair)
    (f : C.Space →ₗ[ℂ] V)
    (hf : ∀ X x, f (C.lieAction (Q.coinductionMap.lieHom X) x) = ξ X (f x))
    (hnil : ∀ X ∈ Q.nilradical, ξ X = 0)
    (hψ : HasSpecifiedInfinitesimalCharacter Q.levi.group (ξ.comp Q.leviToLie) ψ)
    (z : Z) (x : C.Space) : f (lift ℂ C.lieAction z.val x) = ψ (p z) • f x := by
  let D := lift ℂ C.lieAction
  have hzero (a : UniversalEnvelopingAlgebra ℂ L) (ha : a ∈ generatorRightIdeal Q.ambientNilradical) :
      f (D a x) = 0 := by
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨Y, hY, c, rfl⟩ := hb
      obtain ⟨y, hy, rfl⟩ := hY
      rw [map_mul, Module.End.mul_apply, lift_ι_apply]
      change f (C.lieAction (Q.coinductionMap.lieHom y) (D c x)) = 0
      rw [hf, hnil y hy, LinearMap.zero_apply]
    | zero => simp
    | add b c _ _ hb hc => simp only [map_add, LinearMap.add_apply, hb, hc, add_zero]
    | smul b c _ hc => simp only [map_smul, LinearMap.smul_apply, hc, smul_zero]
  have he := hzero _ (hp z)
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at he
  have hLie (X : Q.levi.group.complexLieAlgebra) (v : C.Space) :
      f ((C.lieAction.comp Q.levi.complexInclusion) X v) = (ξ.comp Q.leviToLie) X (f v) :=
    hf (Q.leviToLie X) v
  have h := lift_apply_map_of_intertwines (C.lieAction.comp Q.levi.complexInclusion)
    (ξ.comp Q.leviToLie) f hLie (p z).val x
  rw [lift_comp_apply, hψ (p z), Module.algebraMap_end_apply] at h
  exact he.trans h

/-- A distinguished character can be separated from a successive quotient
using only a parabolic Lie action on that quotient. -/
def ThetaParabolicCoinductionFiltrationStatement (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (S T : Submodule ℂ W) (q : S →ₗ[ℂ] V) : Prop :=
  (∀ z : R.envelopingCenter, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
    generatorRightIdeal Q.ambientNilradical) →
  (∀ X (x : S), ∃ h : π X x.val ∈ S, q ⟨π X x.val, h⟩ = ξ X (q x)) →
  (∀ x, q x = 0 → x.val ∈ T) →
  (∀ X ∈ Q.nilradical, ξ X = 0) →
  HasSpecifiedInfinitesimalCharacter Q.levi.group (ξ.comp Q.leviToLie) ψ →
  χ ≠ ψ.comp p → CoinductionCenterLowers.{u,v,w,w'} Q π χ S T

theorem thetaParabolicCoinductionFiltration (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) (S T : Submodule ℂ W) (q : S →ₗ[ℂ] V) :
    ThetaParabolicCoinductionFiltrationStatement.{u,v,w,w',w''} Q p ξ ψ π χ S T q := by
  intro hproj hq hker hnil hψ hne
  obtain ⟨z, hz, hzero⟩ := center_separates χ (ψ.comp p) hne
  refine ⟨z, hz, ?_⟩
  intro C f hf hS x
  let g := q.comp (f.codRestrict S hS)
  have hg (X : Q.lie) (y : C.Space) : g (C.lieAction (Q.coinductionMap.lieHom X) y) = ξ X (g y) := by
    obtain ⟨h, he⟩ := hq X (f.codRestrict S hS y)
    refine Eq.trans (congrArg q (Subtype.ext ?_)) he
    exact hf X y
  apply hker (f.codRestrict S hS (lift ℂ C.lieAction z.val x))
  change g (lift ℂ C.lieAction z.val x) = 0
  rw [center_apply_of_parabolic_lie_map Q p hproj ξ ψ C g hg hnil hψ]
  change ψ (p z) = 0 at hzero
  rw [hzero, zero_smul]

#check ThetaParabolicCoinductionFiltrationStatement
end Langlands.RealReductive.VoganThetaParabolic
