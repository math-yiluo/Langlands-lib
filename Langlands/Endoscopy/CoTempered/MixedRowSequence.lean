import Langlands.Endoscopy.CoTempered.MixedPairSigned
import Langlands.Endoscopy.CoTempered.MixedBinary
import Langlands.Endoscopy.CoTempered.MixedWhittakerRows
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # The pinned sequence on the prescribed Arthur rows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open TwistedAubert TwistedAubert.GLComplex Langlands.Classification.SpehPair
universe u t l
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {n : ℕ} {d : Fin n → ℕ}
    {D R : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- The pinned complex of a given row, using its actual operator. -/
abbrev ArthurRow.complex (a : ArthurRow.{u,t,l} σ hσ ψ c R)
    (hc : letI := (fieldData F E).topology; Continuous σ) :=
  sourceComplex σ hσ hc a.rep a.finite a.action a.twists

/-- Ordinary identifications of the diagonal row with the original kernel
and of the inducing module for the source row with the original middle. -/
structure RowModels (diag : ArthurRow.{u,t,l} σ hσ ψ c D) (src : ArthurRow.{u,t,l} σ hσ ψ c R)
    (X Y : MixedSign.Space.{u,max u l} F E (∑ j, d j)) where
  tempered : letI := (fieldData F E).topology; (fieldData F E).IsTempered diag.rep.representation
  left : letI := (fieldData F E).topology; diag.rep.representation.Equiv X.representation
  middle : letI := (fieldData F E).topology; src.normalized.model.representation.Equiv Y.representation

namespace RowModels
variable {diag : ArthurRow.{u,t,l} σ hσ ψ c D} {src : ArthurRow.{u,t,l} σ hσ ψ c R}
    {X Y Z U V : MixedSign.Space.{u,max u l} F E (∑ j, d j)}
    (r : RowModels diag src X Y)
    (s : Original.{u,l} (fieldData F E) (∑ j, d j) X Y Z)
    (hc : letI := (fieldData F E).topology; Continuous σ)
    {M : (fieldData F E).Multisegment.{max u l,u}} {k : ℕ}

include r s in
theorem finite : letI := (fieldData F E).topology; src.normalized.model.HasFiniteLength :=
  letI := (fieldData F E).topology
  Derivative.hasFiniteLength_of_equiv r.middle.symm s.finiteY

/-- The complex of the inducing module uses the operator in the source
row's normalization, before descent. -/
abbrev middleComplex :=
  sourceComplex σ hσ hc src.normalized.model (r.finite s) src.normalized.op.op
    src.normalized.op.intertwine

/-- The equivalence of the right end is forced by the strong head property. -/
def extension : letI := (fieldData F E).topology
    MixedTransition.Extension diag.rep.representation src.normalized.model.representation
      src.rep.representation := by
  let := (fieldData F E).topology
  have e := src.normalized.standard.2.2.1.nonempty_equiv_of_quotient_of_surjective
    r.middle.toIntertwiningMap r.middle.surjective s.simpleZ s.q s.exact.2.1
  exact s.extension.changeModels r.left r.middle e.some.symm

/-- The two arrows commute with the actual pinned actions. -/
def sequence : Sequence (diag.complex hc) (r.middleComplex s hc) (src.complex hc) := by
  let := (fieldData F E).topology
  let e := r.extension s
  have h := src.normalized.restricts diag.normalized diag.pos diag.irreducible r.tempered
    diag.twists e.j e.q e.inj e.exactness
  exact ⟨e.j,e.q,e.inj,e.exactness,e.surj,rfl,rfl,fun x => (h x).symm,
    src.normalized.descends e.q⟩

include r in
theorem standard (h : IsStandardQuotient M Y) : IsStandardQuotient M src.normalized.model :=
  letI := (fieldData F E).topology
  h.of_surjective (SmoothRep.ofHom r.middle.symm.toIntertwiningMap) r.middle.symm.surjective

include r in
theorem middleDual (h : IsStandardQuotient M Y)
    (y : DualPair.{u,l} (fieldData F E) Y V (supportDegree M) k) :
    DualPair.{u,l} (fieldData F E) src.normalized.model V (supportDegree M) k :=
  letI := (fieldData F E).topology
  ⟨(SupportAt.standard.{u,l} src.pos (r.standard h)).1,y.target,
    y.forward.sourceEquiv r.middle,y.backward.equiv r.middle.symm⟩

include r in
theorem leftDual (x : DualAt.{u,l} (fieldData F E) X U k) :
    DualAt.{u,l} (fieldData F E) diag.rep U k :=
  letI := (fieldData F E).topology
  x.sourceEquiv r.left

variable {S T : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    (lift : Option (QuadraticWeilLift F E))
    (sub : ArthurRow.{u,t,l} σ hσ ψ c S) (tgt : ArthurRow.{u,t,l} σ hσ ψ c T)
    (hY : IsStandardQuotient M Y) {β : ℂ}
    (ex : TerminalSign (diag.complex hc) sub.rep sub.action (MixedCross.sign lift R))
    (ez : TerminalSign (src.complex hc) tgt.rep tgt.action β)

include r s hY ex ez in
/-- The isolated comparison on identified row models. -/
theorem single {e : ℕ} (he : 0 < e) (h₀ : e+e = ∑ j, d j)
    (B : MixedSign.Space.{u,max u l} F E e)
    (y : DualPair.{u,l} (fieldData F E) Y (halfPair he h₀ B) (supportDegree M) k) :
    letI := (fieldData F E).topology
    ∃ ext : MixedTransition.Extension sub.rep.representation (halfPair he h₀ B).representation
        tgt.rep.representation,
      Nonempty (Signed ext (glTwist σ (∑ j, d j) hσ) (MixedCross.sign lift R) β
        sub.action tgt.action) :=
  signedSingle.{u,t,l} lift R sub tgt (r.sequence s hc) (r.standard hY) he h₀ B
    (r.middleDual hY y) rfl diag.irreducible src.irreducible ex ez

include r s hY ex ez in
/-- The family comparison on identified row models with a specified isolated embedding. -/
theorem family {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a+b = ∑ j, d j)
    (he : 0 < e) (h₀ : e+e = b) (P : MixedSign.Space.{u,max u l} F E a)
    (Q : MixedSign.Space.{u,max u l} F E b) (B : MixedSign.Space.{u,max u l} F E e)
    (y : DualPair.{u,l} (fieldData F E) Y (pairModel ha hb h P (halfPair he h₀ B) 0 0)
      (supportDegree M) k)
    (x : DualAt.{u,l} (fieldData F E) X (pairModel ha hb h P Q 0 0) (supportDegree M)) :
    letI := (fieldData F E).topology
    ∀ j₀ : Q.representation.IntertwiningMap (halfPair he h₀ B).representation,
      Function.Injective j₀ →
    ∃ (ext : MixedTransition.Extension sub.rep.representation
          (pairModel ha hb h P (halfPair he h₀ B) 0 0).representation tgt.rep.representation)
      (ι : sub.rep.representation.Equiv (pairModel ha hb h P Q 0 0).representation),
      (∀ x, ext.j x = pairMap ha hb h P j₀ (ι x)) ∧
        Nonempty (Signed ext (glTwist σ (∑ j, d j) hσ) (MixedCross.sign lift R) β
          sub.action tgt.action) := by
  intro j₀ hj
  exact signedFamily.{u,t,l} lift R sub tgt (r.sequence s hc) (r.standard hY)
    ha hb h he h₀ P Q B (r.middleDual hY y) (r.leftDual x) rfl diag.irreducible
      src.irreducible j₀ hj ex ez

end RowModels
end Langlands.Endoscopy.CoTempered.MixedOperators
