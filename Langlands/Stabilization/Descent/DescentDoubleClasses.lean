import Langlands.Endoscopy.LocalDuality.AbelianH1
import Mathlib.GroupTheory.DoubleCoset

/-! # Double classes in the descent set -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w

/-- An inclusion on geometric points with locally constant Galois orbit maps. -/
structure DescentInclusion (Γ : Type u) (I : Type v) (G : Type w) [Group Γ]
    [TopologicalSpace Γ] [Group I] [Group G] [MulDistribMulAction Γ I]
    [MulDistribMulAction Γ G] where
  j : I →* G
  inj : Function.Injective j
  equivariant : ∀ (σ : Γ) (i : I), j (σ • i) = σ • j i
  lc : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g)

namespace DescentInclusion

variable {Γ : Type u} {I : Type v} {G : Type w} [Group Γ] [TopologicalSpace Γ]
  [Group I] [Group G] [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
  (D : DescentInclusion Γ I G)

/-- The set $Y^\star$ in VII.7.3. -/
def Y : Set G := {y | ∀ σ : Γ, boundary Γ y σ ∈ D.j.range}

/-- The cocycle with values in the smaller group. -/
def cocycle (y : D.Y) : Cocycle Γ I := by
  refine ⟨fun σ => (y.property σ).choose, fun σ τ => D.inj ?_⟩
  rw [map_mul, D.equivariant, (y.property (σ * τ)).choose_spec,
    (y.property σ).choose_spec, (y.property τ).choose_spec]
  simp only [boundary, mul_smul, smul_mul', smul_inv']
  group

/-- The pointed cohomology class attached to a descent representative. -/
def invClass (y : D.Y) : LocallyConstantH1 Γ I := by
  refine lcClass (D.cocycle y) (IsLocallyConstant.desc _ D.j ?_ D.inj)
  have h : D.j ∘ (D.cocycle y).val = boundary Γ y.val :=
    funext fun σ => (y.property σ).choose_spec
  rw [h]
  exact (D.lc y.val).comp (fun g => y.val * g⁻¹)

/-- Double class modulo geometric points on the left and fixed points on the right. -/
def doubleClass (y : D.Y) := DoubleCoset.mk D.j.range (fixedGroup Γ G) y.val

/-- Classes which become trivial in the ambient group. -/
def kernelSet : Set (LocallyConstantH1 Γ I) :=
  {x | mapH1 D.j D.equivariant x.val = neutral Γ G}

end DescentInclusion

/-- The double class parametrization of VII.7.5(6)–(7), including its
restriction to any set of representatives. -/
def DescentDoubleClassesStatement : Prop :=
  ∀ (Γ : Type u) (I : Type v) (G : Type w) [Group Γ] [TopologicalSpace Γ]
    [Group I] [Group G] [MulDistribMulAction Γ I] [MulDistribMulAction Γ G]
    (D : DescentInclusion Γ I G),
    (∀ (y : D.Y) (σ : Γ), D.j ((D.cocycle y).val σ) = boundary Γ y.val σ) ∧
    (∀ x y : D.Y, D.invClass x = D.invClass y ↔ D.doubleClass x = D.doubleClass y) ∧
    Set.range D.invClass = D.kernelSet ∧
    ∃ e : Set.range D.doubleClass ≃ D.kernelSet,
      (∀ y : D.Y, (e ⟨D.doubleClass y, y, rfl⟩).val = D.invClass y) ∧
      ∀ S R : Set D.Y, Set.InjOn D.doubleClass R → D.doubleClass '' R = D.doubleClass '' S →
        Set.BijOn D.invClass R (D.invClass '' S)

end Langlands.Stabilization.Descent
