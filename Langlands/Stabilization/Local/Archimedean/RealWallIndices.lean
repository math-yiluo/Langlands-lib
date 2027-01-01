import Langlands.Stabilization.Local.Archimedean.RealWallAverage
import Langlands.Stabilization.Local.Archimedean.RealOrdinaryJump
import Mathlib.GroupTheory.Index

/-! # The two index computations for endoscopic real jumps -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace Langlands.Stabilization.Local.Archimedean

/-- The map from the first kernel onto the second in the diagram on
p. 1051, followed by the map in its top row. The kernel of `project`
represents the third kernel. `R` is the dual centre quotient defining
the stable jump, and `mult` is the coroot length ratio. -/
structure WallKernel (T R : Type) [Group T] [Fintype R] where
  K₁ : Type
  C : Type
  [kGroup : Group K₁]
  [cGroup : Group C]
  [fk : Fintype K₁]
  [fc : Fintype C]
  project : K₁ →* T
  restrict : T →* C
  exactness : project.range = restrict.ker
  onto : Function.Surjective restrict
  mult : ℕ
  rootIndex : Fintype.card C = mult * Fintype.card R

attribute [instance] WallKernel.kGroup WallKernel.cGroup WallKernel.fk WallKernel.fc

/-- The compact lifts above the original inner form. `classes` indexes
conjugacy classes in the stable class of the compact direction. -/
structure WallLifts (Q : Type) (c : Bool) (i j : ℕ) where
  classes : Type
  [finite : Fintype classes]
  q : classes → Q
  onto : Function.Surjective q
  base : Q
  count : Fintype.card classes = 2 ^ c.toNat
  fibre : Nat.card {a // q a = base} * j = i
  pos : 0 < j

attribute [instance] WallLifts.finite

/-- IX.4.5 (5) and the passage from (18)–(19) to (20). -/
def RealWallIndicesStatement : Prop :=
  (∀ {T R : Type} [Group T] [Fintype T] [Group R] [Fintype R]
    (K : WallKernel T R) (l l' : ℝ), l = K.mult * l' →
    wallIndex K.K₁ * wallIndex R * (l' : ℂ) =
      wallIndex T * (Nat.card K.project.ker : ℂ)⁻¹ * l) ∧
  ∀ {Q : Type} [Fintype Q] {c : Bool} {i j : ℕ}, WallLifts Q c i j →
    i * Fintype.card Q = 2 ^ c.toNat * j ∧
    ∀ (g : ℝ → ℂ) (a : ℂ) (v : Q → ℝ → ℂ), WallLimits g a (-a) →
      (∀ y, (v y =ᶠ[𝓝[≠] (0 : ℝ)] g) ∨
        (v y =ᶠ[𝓝[≠] (0 : ℝ)] (fun r => -g (-r)))) →
      WallLimits (fun r => (i : ℂ) * (∑ y, (j : ℂ)⁻¹ * v y r) - 2 ^ c.toNat * g r) 0 0

end Langlands.Stabilization.Local.Archimedean
