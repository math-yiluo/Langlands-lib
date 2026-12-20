import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.CoTempered.OneBlock
import Langlands.Endoscopy.CoTempered.LocalHalving
import Langlands.Endoscopy.CoTempered.PairedExtension

/-! # The selected occurrence in the one-block induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u g r i o t v k a

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    {X : StarData.{u,g,r,i,o}}

/-- Compare the marked diagram with the binary realization of the packet
induction. Only occurrences are matched. No equality of the two inclusions
or scalar action on either copy is required. -/
structure StarAt (y : N.Occ) (T : StarKeyData X B p) (M : StarMaps X) : Prop where
  inducing : T.inducingOcc = y.1
  ambient : T.ambientOcc = N.matchOcc y
  smooth : IsSmooth (R.blockRep p T.j ((B.packet p.residual).toSupport y.1))
  induction : HEq X.I (PairedExtension.ind (R.blockModel p T.one T.j)
    (R.blockRep p T.j ((B.packet p.residual).toSupport y.1)) smooth)
  paired : HEq M.paired
    (R.blockOp p T.one T.j p.flipAll ((B.packet p.residual).toSupport y.1)).selfMap

/-- The data on which the scalar calculation of Corollary 6.5.2 is used. -/
def StarTest (M : StarMaps X) : Prop :=
  M.Specialization ∧ X.Equation ∧ ∃ c : ℂ, LocalFactor.ExtendsAtZero X.factors.ratio c ∧
    ∀ v, M.paired (M.vertical v) = c • M.vertical (M.top v)

/-- The diagram at a selected occurrence, for each inducing occurrence. -/
def HasStarTests : Prop :=
  ∀ d : (B.packet p.residual).Occ, ∃ (b : N.Summand ((B.packet p.residual).label d))
    (X : StarData.{u,g,r,i,o}) (T : StarKeyData X B p) (M : StarMaps X),
      StarAt R p N ⟨d,b⟩ T M ∧ StarTest M

/-- The component value of the reflection and the passage from the marked
inclusion to the occurrence in the local splitting. The last implication
uses the star equation and the specialized diagram for each inducing occurrence. -/
def StarSummandStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x),
    (∀ {X : StarData.{u,g,r,i,o}} (T : StarKeyData X B p),
      X.ambientValue = B.sign x T.ambientOcc (p.component p.flipAll)) ∧
    ∀ (N : p.Counts) (S : R.Splitting p N), (B.packet x).MultiplicityFree →
      (∀ (y : N.Occ) {X : StarData.{u,g,r,i,o}} (T : StarKeyData X B p) (M : StarMaps X),
        StarAt R p N y T M → M.Acts → R.OnSummand p N S p.flipAll y) ∧
      (HasStarTests.{u,g,r,i,o,t,v,k,a} R p N → R.Distinguished p N S)

end Langlands.Endoscopy.CoTempered
