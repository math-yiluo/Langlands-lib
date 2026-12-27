import Langlands.Stabilization.Global.SimpleClassical
import Langlands.Group.GL.Maps

/-! # Simple unitary coordinates at split places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.EvenOrthogonal (Cuts)
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Global
universe u w
namespace SimpleSplit
variable {F : Type u} [Field F] {N n : ℕ} {c d : Cuts n}

/-- Read a general linear element in block coordinates, allowing an arbitrary
ordering of the coordinate axes. -/
def Displays {I : Type} (m : I → ℕ) (x : ∀ j, GeneralLinear (m j) F)
    (g : GeneralLinear N F) : Prop :=
  ∃ a : (Σ j, Fin (m j)) ≃ Fin N,
    (∀ j r s, g (a ⟨j,r⟩) (a ⟨j,s⟩) = x j r s) ∧
    ∀ j k, j ≠ k → ∀ r s, g (a ⟨j,r⟩) (a ⟨k,s⟩) = 0

/-- The same collection of blocks in possibly different positions. -/
def Reorders (g h : GeneralLinear N F) : Prop :=
  ∃ (I : Type) (m : I → ℕ) (x : ∀ j, GeneralLinear (m j) F),
    Displays m x g ∧ Displays m x h

/-- The pinned inverse transpose with trivial field action. -/
def dual (s : ℕ) : GeneralLinear s F ≃* GeneralLinear s F :=
  glTwist (1 : F ≃ₐ[F] F) s (one_mul 1)

/-- A sign exchanges the two split factors and dualizes both. -/
def transport (B : BlockMap c d) (x : Bool → c.Blocks F) : Bool → d.Blocks F :=
  fun b j => if B.sign j = 0 then B.read (x b) j else dual _ (B.read (x (!b)) j)

/-- Two copies of each outer block and one residual block. -/
abbrev Slots (c : Cuts n) := Option (↥c.ends × Bool)

def width (c : Cuts n) (r : ℕ) : Slots c → ℕ
  | none => r
  | some (j,_) => c.width j

/-- The second member of each pair enters the linear group in dual coordinates. -/
def blocks {r : ℕ} (x : Bool → c.Blocks F) (y : GeneralLinear r F) :
    ∀ j, GeneralLinear (width c r j) F
  | none => y
  | some (j,false) => x false j
  | some (j,true) => dual _ (x true j)

end SimpleSplit
open SimpleSplit

/-- Split paired transport, conjugacy under block changes and its application
at the top coordinate of a compatible family. -/
def SimpleSplitStatement : Prop :=
  SimpleRationalStatement.{u,u,w} → ∀ {F : Type u} [Field F] (N : ℕ),
    (∀ (n r : ℕ) (c d : Cuts n) (B : BlockMap c d) (x : Bool → c.Blocks F)
      (y : GeneralLinear r F) (g h : GeneralLinear N F),
      Displays (width c r) (blocks x y) g →
      Displays (width d r) (blocks (transport B x) y) h → Reorders g h) ∧
    (∀ g h : GeneralLinear N F, Relation.EqvGen Reorders g h →
      ∃ σ : Equiv.Perm (Fin N), GeneralLinear.permutation N F σ * g *
        (GeneralLinear.permutation N F σ)⁻¹ = h) ∧
    ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k] (Z : LocalFamily.{u,w} k) (e : Z.Ell)
      (i : rationalPoints (Z.upper e).H ≃* GeneralLinear N F),
      SimpleClassical.Charts Z e i Reorders → Z.SimpleGeometry e

end Langlands.Stabilization.Global
