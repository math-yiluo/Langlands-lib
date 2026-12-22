import Langlands.Endoscopy.TwistedAubert.ColumnSocle
import Langlands.Endoscopy.TwistedAubert.ColumnGeometry
import Langlands.Endoscopy.CoTempered.MixedDiagonalRows

/-! # The terminal sign between the generic input and the normalized quotient -/

noncomputable section
namespace Langlands.Endoscopy
open Aubert Aubert.ActualCutComplex GeneralLinear SmoothRep MeasureTheory HarmonicAnalysis
open Whittaker
universe u v w i g r o a l b d z

namespace TwistedAubert.GLComplex.Columns
open Geometric CuspidalSupport
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {n m : ℕ}
    {X Y : GLComplex.{b,d} E.canonicalTopologicalData n}
    (L : Y.Columns)

/-- The same support, pinned involution and normalization on the generic
representation and its standard induction. -/
structure NormalizedSource (X : GLComplex.{b,d} E.canonicalTopologicalData n)
    (ψ : @UnitaryAdditiveCharacter E.Carrier _ E.canonicalTopologicalData.topology) : Prop where
  irreducible : (action E.canonicalTopologicalData X.A).IsIrreducible
  support : L.SameSupport X irreducible
  twist : X.θ = Y.θ
  generic : letI := E.canonicalTopologicalData.topology
    X.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n)
  induced : letI := E.canonicalTopologicalData.topology
    Y.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n)

variable {L} {ψ : @UnitaryAdditiveCharacter E.Carrier _ E.canonicalTopologicalData.topology}
    (S : L.NormalizedSource X ψ)

include S in
theorem NormalizedSource.embedding (hn : 0 < n) : Nonempty (X.Embedding Y) :=
  L.embedding hn ψ S.irreducible S.support S.twist S.generic S.induced

set_option maxHeartbeats 1500000 in
include S in
theorem NormalizedSource.terminal (hn : 0 < n)
    {F : Type z} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hc : letI := E.canonicalTopologicalData.topology; Continuous σ)
    (hp : letI := E.canonicalTopologicalData.topology; X.θ.toMulEquiv = glTwist σ n hσ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GeneralLinear n E.Carrier) V} (hπ : π.IsIrreducible)
    (q : (action E.canonicalTopologicalData Y.A).IntertwiningMap π) (hq : Function.Surjective q)
    (A : V ≃ₗ[ℂ] V) (hA : ∀ y, q (Y.T y) = A (q y))
    (geo : L.WeylData m) :
    X.TerminalComparison π A ((-1 : ℂ)^m) := by
  let := E.canonicalTopologicalData.topology
  let := E.canonicalTopologicalData.valuativeRel
  let := E.canonicalTopologicalData.localField
  let := E.canonicalTopologicalData.generalLinearTopologicalGroup n
  let := E.canonicalTopologicalData.generalLinearT2Space n
  let := E.canonicalTopologicalData.generalLinearLocallyCompactSpace n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.Carrier n
  let := borel (GeneralLinear n E.Carrier)
  let : BorelSpace (GeneralLinear n E.Carrier) := ⟨rfl⟩
  obtain ⟨j⟩ := S.embedding hn
  obtain ⟨Z,⟨seq⟩⟩ := j.sequence σ hσ hc hp
  apply geo.terminalComparison ψ hn seq S.irreducible hπ q hq A hA Measure.haar
  change Function.Involutive X.θ.toMulEquiv
  rw [hp]
  exact glTwist_involutive σ n hσ

end TwistedAubert.GLComplex.Columns

namespace Classification.PacketTable.GLComparison
open TwistedAubert AubertFamily Parameter.DualPairs
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s E.canonicalTopologicalData)

set_option maxHeartbeats 1500000 in
theorem normalized_of_source {N : ℕ} (U : B.AubertFamily.{u,v,w,i,g,r,o,l} N)
    {F : Type z} [Field F] [Algebra F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1)
    (hc : letI := E.canonicalTopologicalData.topology; Continuous σ)
    (hp : letI := E.canonicalTopologicalData.topology; Y.X.θ.toMulEquiv = glTwist σ x.G.degree hσ)
    {ψ : @UnitaryAdditiveCharacter E.Carrier _ E.canonicalTopologicalData.topology}
    (hn : 0 < x.G.degree) {I : GLComplex.{b,d} E.canonicalTopologicalData x.G.degree}
    {L : I.Columns} (S : L.NormalizedSource Y.X ψ)
    (q : letI := E.canonicalTopologicalData.topology; (action E.canonicalTopologicalData I.A).IntertwiningMap (glRep D x Y.target))
    (hq : Function.Surjective q)
    (hA : ∀ y, (D.gl x).extension (q y) = q (I.T y))
    {P T : Multiset U.R.Class}
    (hl : Labeling U.R.dual ((B.P x).blocks.bind U.R.classes) P T)
    (geo : L.WeylData P.card) :
    U.Normalized D x Y.cuts := by
  obtain ⟨j⟩ := S.embedding hn
  exact Y.normalized_of_weyl U σ hσ hc hp ψ hn j L q hq hA hl geo

end Classification.PacketTable.GLComparison

namespace CoTempered.MixedOperators.RowContext
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
universe t

set_option maxHeartbeats 1800000 in
/-- Apply the sign calculation at the chosen two occurrences of a family. -/
theorem terminal_of_columns {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (r : RowContext.{u,t,l} F E) {k : ℕ} {a : Fin k → ℕ}
    {Y : ∀ i, ARep nonarchimedean (weilSubgroup F E) (a i)}
    (src : r.Row Y) (tgt : r.Row (fun i => swapRep (Y i)))
    {I : TwistedAubert.GLComplex.{u,l} (fieldData F E) (∑ i, a i)}
    {L : I.Columns}
    {ψ : @UnitaryAdditiveCharacter E.field _ (fieldData F E).topology}
    (S : L.NormalizedSource (src.complex r.continuous) ψ)
    (q : letI := (fieldData F E).topology
      (TwistedAubert.action (fieldData F E) I.A).IntertwiningMap tgt.rep.representation)
    (hq : Function.Surjective q) (hA : ∀ y, q (I.T y) = tgt.action (q y))
    {m : ℕ} (geo : L.WeylData m) (hs : MixedCross.sign r.lift Y = (-1 : ℂ)^m) :
    TerminalSign (src.complex r.continuous) tgt.rep tgt.action (MixedCross.sign r.lift Y) := by
  rw [hs]
  exact S.terminal src.pos r.σ r.square r.continuous rfl tgt.irreducible q hq tgt.action hA geo

end CoTempered.MixedOperators.RowContext
end Langlands.Endoscopy
