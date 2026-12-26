import Langlands.Endoscopy.CoTempered.MixedAllAlign
import Langlands.Endoscopy.Classification.SwapOrdered
import Langlands.Endoscopy.Classification.OrderedAubert
import Langlands.Endoscopy.Classification.OrderedLifting
import Langlands.Endoscopy.Classification.LocalAubertReference

/-! # Ordered transfer inputs for the mixed comparison at all labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedAllCommon
open Langlands.Endoscopy.Classification Packet Parameter PacketTable PacketTable.Transfers
open MixedComparisonKeys
open scoped Classical
universe u g r i o w t v k a l

/-- The general character, Levi, and orbital statements used at the mixed keys. -/
structure Lemmas : Prop where
  character : LocalGroup.InductionCharacterStatement.{g,r}
  expansion : ComponentExpansionStatement.{t,v,k,i,g,r,o}
  jacquet : OrderedJacquetStatement.{t,v,k,i,g,r,o,a}
  induction : OrderedInductionStatement.{t,v,k,i,g,r,o,a}
  sign : LeviSubdivision.LeviSignStatement.{0,0,0}
  lifting : OrderedLiftingStatement.{t,v,k,i,g,r,o,a}

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- The test lifting at `x` and the ordered cuts at `y` use comparable
orbital rows. Totality at `x` asks for a product test in the tensor span. -/
def Geometry (D : B.Transfers.{t,v,k,i,g,r,o,a}) (M : B.Models) (y x : Key K)
    (move : A (B.P y).I ≃+ A (B.P x).I) : Prop :=
  ∀ s, ∃ (Y : D.OrderedCuts x (move s)) (Z : D.OrderedCuts y s),
    Y.Realizes ∧ Y.PureImage ∧
    (∀ f, B.S.Support (B.P x) (move s) f →
      ∃ k ∈ OrderedCuts.connectedProducts D x (move s), Y.groupOrbits.Matches f k) ∧
    Y.groupOrbits.Covers Z.groupOrbits ∧ Z.Inputs M

/-- The virtual distributions are computed on smooth terminal models.
The determinant actions, their compatibility and surjectivity are explicit. -/
structure ModelsAt (J : B.Duality) (M : B.Models) (y x : Key K)
    (hG : (B.P x).group = (B.P y).group) : Prop where
  agreement : J = B.duality M
  computes : ∀ H π, (M H).Computes π
  onto : ∀ H, Function.Surjective (J.dual H)
  twists : B.C.kind (B.P x).group = .evenO →
    ∃ (d : B.S.DetTwist (B.P y).group) (e : B.S.DetTwist (B.P x).group),
      Nonempty (B.Action y d) ∧ Nonempty (B.Action x e) ∧
      (∀ π, irrEquiv J onto hG.symm (d.twist π) = e.twist (irrEquiv J onto hG.symm π)) ∧
      ∀ π, J.sign _ (d.twist π) = J.sign _ π

end

/-- Recover the common hypotheses for the comparison, including the ordered
Aubert identity on the mixed source and transport of actual factor tests. -/
def AllCommonStatement : Prop :=
  Lemmas.{g,r,i,o,t,v,k,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} {P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)}
    {T : MixedAllMove.Data P} {J : (L.table K).Duality} {M : (L.table K).Models},
    MixedAllAlign.Aligned T G → ModelsAt J M P.y P.x T.hG →
    Geometry (L.transfer K) M P.y P.x T.move →
    MixedAllFactors.Conditions (L.transfer K) J P.y P.x T.move

end Langlands.Endoscopy.CoTempered.MixedAllCommon
