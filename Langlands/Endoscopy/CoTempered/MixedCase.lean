import Langlands.Endoscopy.CoTempered.StarPacketFamily
import Langlands.Endoscopy.CoTempered.MixedSplit
import Langlands.Endoscopy.CoTempered.MixedShift
import Langlands.Endoscopy.CoTempered.MixedOpposite

/-! # Scalar induction from the two marked packets of AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.Transfers.Operators
open Packet Parameter MixedReplacement
open scoped Classical
universe u g r i o w t v k a l n f j₁
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

namespace MixedCase
variable (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
  (C : StarChain c.X.φ₀ c.X.p₀) (D' : StarData.{u,g,r,i,o})
  (E : MixedGamma.Expansion c.X C D')
  {x y z : Key K} {p : B.Presentation x} {N : p.Counts} (j : N.Occ)
  {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
  {dual : W → W} {hg : dual c.X.block = c.X.block} {hρ : dual C.ρ = C.ρ}
  (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)

/-- At the same type, relate the hatted split to the marked summand and
identify the tempered label of the corresponding head. -/
structure Same where
  Y : MixedSplit.Family c.X.D.factors.lift E.A (swapRep c.X.D.factors.gl)
  diag : MixedRank.Diagonal c.X.D.factors.lift Y.X (MixedShift.replacement c.X C dual hρ hg).blocks
  T : MixedPairing.Comparison J y x
  s : Packet.A (B.P y).I
  norm : MixedSplit.Normalizations.{u,t,v,k,i,g,r,o,a,n} c.X.D.factors.lift E.A
    (swapRep c.X.D.factors.gl) c.X.D.factors.ψE c.X.D.factors.μ Y T s
  paired : B.Paired y
  move : T.move s = p.component p.flipAll
  inverse : T.dual (A.J.ambient ((B.packet x).label (N.matchOcc j))) =
    (B.packet x).label (N.matchOcc j)
  i₀ : (B.packet h.residual).Occ
  inducing : A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient i₀
  coord : (B.P z).I
  erase : A.U.erase s = e coord
  M : MixedShift.Data.{u,g,r,i,o,w,f,j₁} c.X C
  duality : M.dual = dual
  labels : (B.packet z).Occ → M.S.Rep
  values : ∀ b, B.sign z b (e coord) = M.S.gen (labels b) c.X.block c.X.D.b
  identify : ∀ b : L.Summand ((B.packet h.residual).label i₀),
    A.J.ambient ((B.packet x).label (N.matchOcc j)) = A.V.quotient (L.matchOcc ⟨i₀,b⟩) →
    labels (L.matchOcc ⟨i₀,b⟩) = M.τ

end MixedCase

/-- Scalar induction in case (4c), conditional on the realizations of the
mixed induction, its diagram, the parameter expansions and the Jacquet data. -/
def MixedCaseStatement : Prop :=
  MixedReplacementStatement.{w} → MixedActionStatement.{t,v,k,i,g,r,o,a,w} →
  MixedHeadStatement.{t,v,k,i,g,r,o,a,w} → MixedRealizationStatement.{t,v,k,i,g,r,o,a,w} →
  MixedAubertStatement.{t,v,k,i,g,r,o,w,i,o,o,o,o} →
  FiniteActionOrderStatement.{t,v,k,i,g,r,o,a,i} → ActsOfALIRStatement.{t,v,k,i,g,r,o,a} →
  MixedSignStatement.{u,t,v,k,i,g,r,o,a,n} → MixedTransitionStatement.{u,n,n,n} →
  MixedCrossStatement.{u} → MixedPairingStatement.{t,v,k,i,g,r,o,a} → MixedRankStatement.{u,w} →
  MixedSplitStatement.{u,t,v,k,i,g,r,o,a,n,w} → MixedShiftStatement.{u,g,r,i,o,w,f,j₁} →
  MixedOppositeStatement.{u,g,r,i,o,w} → MixedGammaStatement.{u,g,r,i,o,w} →
  InitialZetaStatement → RawZetaStatement → JacquetZetaStatement.{w} →
  StarSummandStatement.{u,g,r,i,o,t,v,k,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseC → ∀ (D' : StarData.{u,g,r,i,o}) (E : MixedGamma.Expansion c.X C D')
    {x y z : Key K} (p : B.Presentation x) (N : p.Counts) (j : N.Occ)
    (q : B.Presentation y) (H : q.Counts) (h : B.Presentation z) (L : h.Counts)
    (dual : W → W) (hg : dual c.X.block = c.X.block) (hρ : dual C.ρ = C.ρ)
    (A : MixedAction R p N q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    (T : StarKeyData D' B p) (M : StarMaps D'),
    (∀ z ∈ c.X.φ₀, dual z.1 = z.1) → StarAt R p N j T M →
    p.residual.G.degree = degree c.X.dim (MixedShift.replacement c.X C dual hρ hg).blocks.residual →
    M.Specialization → MainDiagram.Commutes M.top M.paired M.vertical D'.factors.ratio →
    p.gl T.j = c.pres.gl c.T.j →
    (∀ b, B.C.goodType (B.P x).group b ↔ B.C.goodType (B.P c.key).group b) →
    D'.residual = c.X.D.residual → HEq D'.eτ c.X.D.eτ →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (MixedCase.Same.{u,g,r,i,o,w,t,v,k,a,l,n,f,j₁} c C D' E j A)) →
    StarPacketMixed R c.X

end Langlands.Endoscopy.CoTempered
