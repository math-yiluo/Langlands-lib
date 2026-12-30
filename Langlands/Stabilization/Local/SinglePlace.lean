import Langlands.Stabilization.Geometric.PlaceSplitting
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The surviving tuples of local Levi spaces in MW X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical RealInnerProductSpace
open Langlands.GMFamily Finset

namespace Langlands.Stabilization.Local.SinglePlace

/-- Relative split component coordinates. The local spaces are the quotients
of the bottom split components by those of the indicated local Levi spaces. -/
structure System (ι : Type) where
  D : Type
  [norm : NormedAddCommGroup D]
  [inner : InnerProductSpace ℝ D]
  [fd : FiniteDimensional ℝ D]
  [proper : Nontrivial D]
  L : ι → Type
  [order : ∀ v, PartialOrder (L v)]
  [bot : ∀ v, OrderBot (L v)]
  [top : ∀ v, OrderTop (L v)]
  [finite : ∀ v, Fintype (L v)]
  Z : ∀ v, L v → Type
  [localNorm : ∀ v l, NormedAddCommGroup (Z v l)]
  [localInner : ∀ v l, InnerProductSpace ℝ (Z v l)]
  [localFd : ∀ v l, FiniteDimensional ℝ (Z v l)]
  bottom : ∀ v l, Subsingleton (Z v l) ↔ l = ⊥
  project : ∀ v l, D →ₗ[ℝ] Z v l
  inj : ∀ v, Function.Injective (project v ⊤)

attribute [instance] System.norm System.inner System.fd System.proper System.order System.bot
  System.top System.finite System.localNorm System.localInner System.localFd

namespace System
variable {ι : Type} (P : System ι)

abbrev Tuple := ∀ v, P.L v
abbrev Rows := ∀ v, P.L v → ℂ

def Active (v : ι) : Prop := Function.Surjective (P.project v ⊤)

def single (v : ι) : P.Tuple := fun w => if w = v then ⊤ else ⊥

def diagonal (l : P.Tuple) : P.D →ₗ[ℝ] ∀ v, P.Z v (l v) :=
  LinearMap.pi fun v => P.project v (l v)

/-- Compatible Euclidean coordinates where the full relative spaces agree. -/
def Compatible : Prop :=
  ∀ v, P.Active v → ∀ x y, ⟪P.project v ⊤ x, P.project v ⊤ y⟫ = ⟪x, y⟫

variable [Fintype ι]

/-- Density of the pushed-forward diagonal measure relative to product measure
on the quotient. The complementary directions have been divided out. -/
def weight (l : P.Tuple) : ℝ :=
  if Function.Bijective (P.diagonal l) then
    (gramVolume fun i => WithLp.toLp 2 (P.diagonal l (stdOrthonormalBasis ℝ P.D i)))⁻¹
  else 0

def expansion (r : P.Rows) : ℂ := ∑ l : P.Tuple, (P.weight l : ℂ) * ∏ v, r v (l v)

end System

/-- Under proper ambient comparison, only full rows at a single active place survive. -/
def Statement : Prop :=
  ∀ {ι : Type} [Fintype ι] (P : System ι),
    (∀ v, P.Active v ↔ Module.finrank ℝ P.D = Module.finrank ℝ (P.Z v ⊤)) ∧
    (∀ (l : P.Tuple) v, l v = ⊤ →
      (Function.Bijective (P.diagonal l) ↔ P.Active v ∧ l = P.single v)) ∧
    (P.Compatible → (∀ v, P.weight (P.single v) = if P.Active v then 1 else 0) ∧
      ∀ r s : P.Rows, (∀ v l, l ≠ ⊤ → r v l = s v l) →
        P.expansion r - P.expansion s =
          ∑ v ∈ univ.filter P.Active, (r v ⊤ - s v ⊤) * ∏ w ∈ univ.erase v, r w ⊥)

#check System.weight
#check Statement

end Langlands.Stabilization.Local.SinglePlace
