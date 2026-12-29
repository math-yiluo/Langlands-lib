import Langlands.Endoscopy.CoTempered.OrderedSwap
import Langlands.Endoscopy.CoTempered.MiddleParameters
import Langlands.Endoscopy.Classification.LocalIndex
import Langlands.Endoscopy.Classification.SupportedDescent

/-! # Packet charts from the field catalog and the chosen residual reflections -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind OrderedSwap
open scoped Classical
universe u v w i g r o a t

namespace PacketCoordinates
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators)
    (G : Index (Quadratic W)) (I : Reflections B)

/-- Use the lift of quadratic conjugation fixed in `quadraticAction`. -/
def weilConjugation (H : Index (Quadratic W)) : ConjugationData H.Weil :=
  match H with
  | .oddSO _ => .untwisted _
  | .sp _ => .untwisted _
  | .evenO _ _ _ => .untwisted _
  | .unitary q _ =>
    let w := q.property.2.1.choose
    let hw : w ^ 2 ∈ q.val.ker := by
      change q.val (w ^ 2) = 1
      rw [map_pow, q.property.2.2]
    .ofLift q.val.ker w hw

/-- Keep the block representatives, base key and field of the coordinates. -/
def withFamilyConjugation (A : PacketCoordinates B) : PacketCoordinates B :=
  { A with conj := weilConjugation A.base.G }

/-- Only the residual factor of the Levi moves the representative. -/
def residualPoint {x : Key K} (p : B.Presentation x) : (R.model p).P :=
  if h : OrderedSwap.Outer B p.residual then
    (R.model p).lift (1, (I p.residual h).ε)
  else 1

/-- The component check on the Levi embedding at one point per parabolic. -/
def PreservesReflection : Prop :=
  ∀ (x : Key K), InRange G x → ∀ (p : B.Presentation x) (h : OrderedSwap.Outer B p.residual),
    ((R.model p).lift (1, (I p.residual h).ε)).val ∉ (B.group x).identity

/-- Read the shift through the same Levi embedding for every normalizer action. -/
def UsesReflections {A : PacketCoordinates B} {R : D.Operators}
    {G : Index (Quadratic W)} (Y : A.Charts R G) : Prop :=
  ∀ x hx p T, ((Y x hx p).lift T).epsilon = residualPoint R I p

end PacketCoordinates
open PacketCoordinates

/-- The ordered component data and catalog determine unique packet charts
before the analytic tests and the choice of splittings. -/
def OrderedChartConstructionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {D : B.Transfers.{u,v,w,i,g,max g r,o,a}}
    (A : PacketCoordinates B) (R : D.Operators) (G : Index (Quadratic W))
    (I : Reflections B) {V : Type t} [Group V] [TopologicalSpace V]
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)},
    B.BlockModels ρ → (∀ x, B.Presents x) → CatalogConditions B →
    (∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b) →
    B.TrivialEndpoint → PreservesReflection R G I →
    ∃! Y : A.withFamilyConjugation.Charts R G, UsesReflections I Y

end Langlands.Endoscopy.CoTempered
