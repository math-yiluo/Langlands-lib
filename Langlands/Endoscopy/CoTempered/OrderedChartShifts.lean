import Langlands.Endoscopy.CoTempered.OrderedChartConstruction
import Langlands.Endoscopy.CoTempered.StarBounded
import Langlands.Endoscopy.Classification.ProperPairCharts
import Langlands.Endoscopy.Classification.WordInduction

/-! # Component coordinates and shifts of the packet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet OrderedSwap PacketCoordinates MeasureTheory
open scoped Classical
universe u v w i g r o a

namespace PacketCoordinates
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators)
    (G : Index (Quadratic W)) (I : Reflections B)

/-- Identity geometry at empty presentations and ordinary parabolic charts
for positive presentations with full even orthogonal residual of nonzero rank. -/
def ComponentCoordinates : Prop :=
  ∀ (x : Key K), InRange G x → R.EmptyGeometry x ∧
    ∀ (p : B.Presentation x), 0 < p.t → OrderedSwap.Outer B p.residual →
      Nonempty (PacketTable.Transfers.Operators.SliceChart.{u,v,w,i,g,r,o,a} R p)

/-- Exact shifts on the parabolic subgroup, the normalized section values
and the extension on the inducing space. -/
def WordShifts {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    (Y : A.Charts R G) : Prop :=
  ∀ (x : Key K) (hx : InRange G x) (p : B.Presentation x) (T : Action R p) (z : p.Word),
    let J := (Y x hx p).lift T
    let n := p.word z
    let m : R.linear.Levi p := (1, OrderedSwap.shift I p.residual z.s₀)
    J.shift n.1.toAdd = (R.model p).lift m ∧
    ∀ c : p.Class,
      (∀ f y, J.raw c n f y = R.linear.inducing p c m⁻¹ ((R.normalized p z.toWeyl c f).1.1 y)) ∧
      ∀ v, J.extension c n v =
        (R.extension p z.toWeyl n.1.toAdd c).toLinearEquiv (R.linear.inducing p c m v)

end PacketCoordinates

/-- Read the component check through any section of the Levi projection.
The ordered shift agrees with the packet shift on every representative word. -/
def OrderedChartShiftsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    (R : D.Operators) (G : Index (Quadratic W)) (I : Reflections B),
    (ComponentCoordinates R G → PreservesReflection R G I ∧
      ∀ N : ℕ, PreservesReflection (StarBounded.operators N D R) G I) ∧
    ∀ (A : PacketCoordinates B) (Y : A.Charts R G), UsesReflections I Y → WordShifts I Y

end Langlands.Endoscopy.CoTempered
