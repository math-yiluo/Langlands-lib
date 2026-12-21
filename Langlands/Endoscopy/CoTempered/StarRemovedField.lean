import Langlands.Endoscopy.CoTempered.StarPresentationField

/-! # Removing bad blocks over the common field -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardModules
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
universe u g r i o t v k a l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}

/-- The Arthur string for the indicated supercuspidal label in a co-tempered row. -/
def starString (B : PacketTable.{t,v,k,i,g,r,o} K) (label : B.C.Block → Λ) (b : B.C.Block) :=
  HalfMultisegment.gl (label b) 1 ⟨_, B.C.arthurPos b⟩

/-- Catalog and supercuspidal labels of the discarded blocks. The middle
segments return to the catalog as blocks of Arthur length one. -/
structure StarBadLabels (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S) (x : Key K) where
  label : B.C.Block → Λ
  weil : ∀ b ∈ (B.P x).bad, ∀ w,
    Matrix.trace (wdWeil (artinNorm A.P.F A.P.E) (A.M.first b) w).val =
      Matrix.trace (A.E.weil (label b) w).val
  rank : ℕ
  model : S.GLModel rank ((B.P x).bad.bind (starString B label))
  idx : HalfSegment Λ → B.C.Block
  central : ∀ s ∈ centralPart ((B.P x).bad.bind (starString B label)),
    B.C.arthurDim (idx s) = 1 ∧ ∀ w d, Matrix.trace ((A.M.first (idx s)).val (w,d)).val =
      Matrix.trace (A.E.weil s.ρ w).val

/-- Recover the removed parameters, including all string identities and
the zero-exponent part, from labels on the common field. -/
def StarRemovedFieldStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (A : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} {p : (L.table K).Presentation x} {X : StarData.{u,g,r,i,o}}
    {T : StarKeyData X (L.table K) p} {N : p.Counts} {y : N.Occ}
    (H : StarMarked (L.ops K) S T N y), x.G.CoTempered x.ψ → A.domain (L.ops K) H →
    ∀ Y : StarBadLabels A p.residual, ∃ P : RemovedParameters H,
      P.b = Y.rank ∧ P.d = ((L.table K).P p.residual).bad.bind (starString (L.table K) Y.label) ∧
      HEq P.G Y.model ∧ HEq P.blocks A.C ∧ P.L = starString (L.table K) Y.label ∧ P.idx = Y.idx

end Langlands.Endoscopy.CoTempered
