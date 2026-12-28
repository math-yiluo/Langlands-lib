import Langlands.Endoscopy.CoTempered.InitialFiber
import Langlands.Endoscopy.CoTempered.StarJacquetAction
import Langlands.Endoscopy.CoTempered.InitialAscent
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor

/-! # Passing through a flag of Jacquet functors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep SmoothRep.IrreducibleGrothendieckProof
open VirtualRepresentation Aubert.General Finsupp
open _root_.CategoryTheory
open scoped Classical
universe t v k i g r o u w
set_option maxHeartbeats 1800000

namespace InitialFlag
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E] {W : Type w}

/-- The full Jacquet module up to this stage and the models with the
prescribed GL factors attached to each residual label. -/
structure Stage (B : PacketTable.{t,v,k,i,g,r,o} K) where
  H : B.C.G
  M : Type g
  [grp : Group M]
  [top : TopologicalSpace M]
  X : FiniteLengthObject.{0,g,r} ℂ M
  model : B.S.Irr H → SmoothRep.{0,g,r} ℂ M
  simple : ∀ τ, (model τ).IsIrreducible

attribute [instance] Stage.grp Stage.top

def Stage.tag (A : Stage B) (τ : B.S.Irr A.H) := irreducibleIsoClass (A.model τ) (A.simple τ)

/-- The stage before the first cut. -/
def start (q : TableIrr B) : Stage B where
  H := q.1
  M := (B.Y.group q.1).X
  X := ⟨(B.Y.group q.1).model q.2,hasFiniteLength_of_isIrreducible q.2.val.exists_eq.choose_spec.choose⟩
  model := (B.Y.group q.1).model
  simple τ := τ.val.exists_eq.choose_spec.choose

/-- The next functor, its comparison in stages, detection of the next GL
factor on quotients and its action on the individual prescribed models. -/
structure Step (D : TableJacquetData B E W) (b : W) (N : Module.End ℕ (TableIrr B →₀ ℕ))
    (A Z : Stage B) where
  chosen : D.levi A.H (D.rank b) Z.H ≠ none
  F : SmoothRep.{0,g,r} ℂ A.M ⥤ SmoothRep.{0,g,r} ℂ Z.M
  finite : PreservesFiniteLength F
  exactSeq : PreservesFiniteLengthShortExact F
  stages : Z.X.val ≅ F.obj A.X.val
  keep : IrreducibleIsoClass.{0,g,r} ℂ Z.M → Prop
  detect : ∀ Q : FiniteLengthObject.{0,g,r} ℂ Z.M, IsQuotient Q.val Z.X.val →
    InitialProjection.Detects Q.val keep
  column : ∀ π : B.S.Irr A.H, (compositionFactors ⟨F.obj (A.model π),finite _
    (hasFiniteLength_of_isIrreducible (A.simple π))⟩).filter keep =
      InitialFiber.read Z.tag (N (single ⟨A.H,π⟩ 1))

/-- Each step appends a single cut, with the first `m` cuts at zero. -/
inductive Chain (D : TableJacquetData B E W) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (q : TableIrr B) (b : W) (m : ℕ) : ℕ → Stage B → Prop where
  | nil : Chain D N q b m 0 (start q)
  | next {n : ℕ} {A Z : Stage B} : Chain D N q b m n A →
      Step D b (N b (2 * (n + 1 - m) + 1)) A Z → Chain D N q b m (n+1) Z

end InitialFlag
open InitialFlag

/-- The single-model calculations along a flag suffice for the full quotient
in the projection data, including all multiplicities in the ascent word. -/
def InitialFlagStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} (D : TableJacquetData B E W) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    D.Tower → D.Actual N → ∀ (q : TableIrr B) (b : W) (m y : ℕ),
    letI := LocalGroup.isNonarchimedean (B.Y.group q.1)
    ∀ {P M U : Subgroup (B.Y.group q.1).X} (split : IsSemidirectDecomposition P M U)
      (closed : IsClosed (U : Set (B.Y.group q.1).X)), IsUnimodularModulus U closed →
    let J := (jacquetFunctor split closed).obj ((B.Y.group q.1).model q.2)
    ∀ (fin : J.HasFiniteLength) (H : B.C.G) (model : B.S.Irr H → SmoothRep.{0,g,max g r} ℂ M)
      (simple : ∀ τ, (model τ).IsIrreducible),
      Chain D N q b m (m+y) ⟨H,M,⟨J,fin⟩,model,simple⟩ →
      ∀ (a : B.S.Irr H) (Y : SmoothRep.{0,g,max g r} ℂ (B.Y.group q.1).X),
      ((normalizedInductionFunctor split closed).obj (model a)).representation.Equiv Y.representation →
      Nonempty (JacquetProjection.Data q.2 (ascentJacquet N b m y (single q 1)) ⟨H,a⟩ Y)

end Langlands.Endoscopy.CoTempered
