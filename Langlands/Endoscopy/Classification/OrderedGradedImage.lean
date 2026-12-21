import Langlands.Endoscopy.Classification.OrderedImage
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage

/-! # The ordered matrix of orbital values in the simultaneous image filtration -/

noncomputable section
namespace Langlands.Endoscopy
open SimultaneousTransfer
universe u v w i g r o a b c d

namespace SimultaneousTransfer.Layers
variable {F : Diagram.{b,c,d}} (L : Layers F)

/-- The proper coordinates of a single degree, grouped by Levi representative. -/
abbrev Coordinates (n : ℕ) :=
  ∀ p : L.AtDegree n, ∀ j : L.Fiber p.val, (F.stable j.val).Q

def coordinates (n : ℕ) : F.Extended →ₗ[ℂ] L.Coordinates n where
  toFun y _ j := y j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At one elliptic datum, prescribe a set of allowed stable classes. Require
generation at the cuspidal bottom and on each proper graded space. -/
def GradedGenerators (e : F.E) (S : Set (F.stable (F.top e)).Q) : Prop :=
  let V := F.stableCuspidal e ⊓ F.fixed (F.top e)
  V ≤ Submodule.span ℂ (S ∩ (V : Set _)) ∧
    ∀ n (u : L.Coordinates n),
      (∀ p j, u p j ∈ L.stableCusp j.val ⊓ F.fixed j.val) →
      u ∈ Submodule.span ℂ
        (L.coordinates n '' {y | y ∈ F.simultaneous ∧ L.targetBelow (n + 1) y ∧ y (F.top e) ∈ S})

/-- Pass from the graded spaces to the projection of simultaneous families. -/
def GeneratedAt (e : F.E) (S : Set (F.stable (F.top e)).Q) : Prop :=
  let U := F.projected.map (LinearMap.proj e)
  U ≤ Submodule.span ℂ (S ∩ (U : Set _))

end SimultaneousTransfer.Layers

namespace Classification.PacketTable.Transfers
open Packet
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

namespace OrderedCuts
variable (Y : OrderedCuts D x s) {F : Diagram.{b,c,d}} (m : F.Rows) (e : F.E)

/-- The two orbital parameters may vary independently in the stable quotient.
The diagonal indexes precisely the strongly regular transfer rows. -/
structure GridChart where
  point : Y.groupOrbits.Regular → Y.groupOrbits.Regular → (F.stable (F.top e)).Index
  regular : ∀ δ, point δ δ ∈ (m e).regular
  covers : ∀ j : (m e).regular, ∃ δ, point δ δ = j.val
  source : ∀ v, Y.Attained v ↔
    ∃ f, ∀ δ, (m e).row ⟨point δ δ, regular δ⟩ f = v δ
  tests : ∀ k ∈ connectedProducts D x s, ∃ q, ∀ δ ε,
    (F.stable (F.top e)).eval (point δ ε) q = Y.grid k δ ε

/-- Stable classes with matrix realized by one ordered pair of tests. -/
def GridChart.pure {Y : OrderedCuts D x s} {m : F.Rows} {e : F.E}
    (A : Y.GridChart m e) : Set (F.stable (F.top e)).Q :=
  {q | ∃ t : (D.E x s).Tests, ∀ δ ε,
    (F.stable (F.top e)).eval (A.point δ ε) q = Y.grid (pair t) δ ε}

end OrderedCuts

/-- Graded generation descends to a single coordinate. With the simultaneous
image theorem and the orbital chart it supplies the ordered grid condition. -/
def OrderedGradedImageStatement : Prop :=
  (∀ {F : Diagram.{b,c,d}} (L : Layers F) (e : F.E) (S : Set (F.stable (F.top e)).Q),
    L.TargetLeading → L.GradedGenerators e S → Layers.GeneratedAt (F := F) e S) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)
    {F : Diagram.{b,c,d}} (m : F.Rows) (e : F.E) (A : Y.GridChart m e),
    NonarchimedeanStatement F m → (m e).Determines →
    Layers.GeneratedAt (F := F) e A.pure → Y.GridSpan)

end Classification.PacketTable.Transfers
end Langlands.Endoscopy
