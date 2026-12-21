import Langlands.Endoscopy.CoTempered.MixedSegmentRows
import Langlands.Endoscopy.CoTempered.MixedRowSequence
import Langlands.Endoscopy.CoTempered.MixedArthurImage
import Langlands.Representation.Aubert.SupportGrading

/-! # Signed extensions on prescribed rows from ordinary segment identifications -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open TwistedAubert TwistedAubert.GLComplex Langlands.Classification.SpehPair
open Langlands.Classification.SegmentCenter Aubert.ActualCutComplex
universe u t l
set_option maxHeartbeats 2000000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1} {ψ : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {n : ℕ} {d : Fin n → ℕ}
    {D R S T : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

namespace ArthurRow
variable (x : ArthurRow.{u,t,l} σ hσ ψ c R)
    (y : ArthurRow.{u,t,l} σ hσ ψ c (fun j => swapRep (R j)))

/-- The ordinary swap gives an actual terminal model on any presentation
of the source for which the support degree is known. -/
theorem dualOfSwap (h : x.OrdinarySwap y) {U : MixedSign.Space.{u,max u l} F E (∑ j, d j)}
    {k : ℕ} (s : SupportAt.{u,l} (fieldData F E) U k)
    (f : letI := (fieldData F E).topology; x.rep.representation.Equiv U.representation) :
    DualAt.{u,l} (fieldData F E) U y.rep k := by
  let := (fieldData F E).topology
  have a : SupportAt.{u,l} (fieldData F E) x.rep k :=
    s.ofSubquotient (SmoothRep.IsQuotient.isSubquotient
      ⟨SmoothRep.ofHom f.symm.toIntertwiningMap,f.symm.surjective⟩)
  exact ((a.dualAt_iff x.pos x.finite y.irreducible).mpr h).sourceEquiv f.symm

/-- An ordinary swap out of a Langlands head has cuspidal presentations
on both sides. The return degree need not be specified in advance. -/
theorem presentedSwap (h : x.OrdinarySwap y) {M : (fieldData F E).Multisegment.{max u l,u}}
    (hM : M.IsLanglandsHead x.rep) :
    ∃ k, PresentedDual.{u,l} (fieldData F E) x.rep y.rep (supportDegree M) k := by
  let := (fieldData F E).topology
  have s := CuspidalAt.standard.{u,l} (isStandardQuotient_of_isLanglandsHead hM)
  obtain ⟨w,hw⟩ := Aubert.SupportGrading.exists_isSupercuspidalSupport.{u,l}
    (F := E.asPadicField (p := p)) (T := fieldData F E) y.rep y.irreducible
  refine ⟨_,PresentedDual.ofIrreducible x.pos s (CuspidalAt.ofSupport hw)
    x.irreducible y.irreducible ?_⟩
  exact ((s.support x.pos).dualAt_iff x.pos x.finite y.irreducible).mpr h

end ArthurRow

/-- The middle of the signed family, with the residual factor first and
the two opposite half twists of the base second. -/
abbrev familyMiddle {a b e N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a+b = N)
    (he : 0 < e) (h₀ : e+e = b) (P : MixedSign.Space.{u,max u l} F E a)
    (B : MixedSign.Space.{u,max u l} F E e) :=
  pairModel ha hb h P (halfPair he h₀ B) 0 0

namespace SegmentRow
variable {e : ℕ} {B : MixedSign.Space.{u,max u l} F E e} (g : SegmentRow.{u,l} B)
    (op : TerminalProductStatement.{u,l}) (he : 0 < e)
    (lift : Option (QuadraticWeilLift F E)) (hc : letI := (fieldData F E).topology; Continuous σ)
    {diag : ArthurRow.{u,t,l} σ hσ ψ c D} {src : ArthurRow.{u,t,l} σ hσ ψ c R}
    (sub : ArthurRow.{u,t,l} σ hσ ψ c S) (tgt : ArthurRow.{u,t,l} σ hσ ψ c T) {β : ℂ}
    (ex : TerminalSign (diag.complex hc) sub.rep sub.action (MixedCross.sign lift R))
    (ez : TerminalSign (src.complex hc) tgt.rep tgt.action β)

include op ex ez in
/-- The signed isolated extension from the two ordinary model identifications. -/
theorem signedSingle (h₀ : e+e = ∑ j, d j)
    (r : RowModels diag src (g.kernel h₀) (g.middle h₀)) :
    letI := (fieldData F E).topology
    ∃ ext : MixedTransition.Extension sub.rep.representation (halfPair he h₀ B).representation
        tgt.rep.representation,
      Nonempty (Signed ext (glTwist σ (∑ j, d j) hσ) (MixedCross.sign lift R) β
        sub.action tgt.action) :=
  r.single (g.original h₀) hc lift sub tgt (g.standard h₀) ex ez he h₀ B
    ((g.presented h₀ op he).dualPair src.pos)

include op ex ez in
/-- The signed family extension including the factorization of the inclusion
through induction of an isolated map. -/
theorem signedFamily {m i : ℕ} {a : Fin m → ℕ} {b : Fin i → ℕ}
    {P : ∀ j, ARep nonarchimedean (weilSubgroup F E) (a j)}
    {Q : ∀ j, ARep nonarchimedean (weilSubgroup F E) (b j)}
    (res : ArthurRow.{u,t,l} σ hσ ψ c P)
    (hat : ArthurRow.{u,t,l} σ hσ ψ c (fun j => swapRep (P j)))
    (iso : ArthurRow.{u,t,l} σ hσ ψ c Q)
    (low : ArthurRow.{u,t,l} σ hσ ψ c (fun j => swapRep (Q j)))
    (ha : 0 < ∑ j, a j) (hb : 0 < ∑ j, b j) (h : (∑ j, a j) + ∑ j, b j = ∑ j, d j)
    (h₀ : e+e = ∑ j, b j) (f : (∑ j, b j) + ∑ j, a j = ∑ j, d j)
    {M : (fieldData F E).Multisegment.{max u l,u}} (hP : M.IsLanglandsHead res.rep)
    (hM : ∀ C ∈ M, HasCenter C 0) (hg : HasCenter g.seg 0)
    (uP : res.OrdinarySwap hat) (uQ : iso.OrdinarySwap low)
    (j : letI := (fieldData F E).topology
      iso.rep.representation.Equiv (g.kernel h₀).representation)
    (r : RowModels diag src (rightModel f (g.kernel h₀) res.rep)
      (rightModel f (g.middle h₀) res.rep)) : letI := (fieldData F E).topology
    ∃ (j₀ : low.rep.representation.IntertwiningMap (halfPair he h₀ B).representation)
      (ι : sub.rep.representation.Equiv (pairModel ha hb h hat.rep low.rep 0 0).representation)
      (ext : MixedTransition.Extension sub.rep.representation
        (familyMiddle ha hb h he h₀ hat.rep B).representation tgt.rep.representation),
      (∀ x, ext.j x = pairMap ha hb h hat.rep j₀ (ι x)) ∧
      Nonempty (Signed ext (glTwist σ (∑ j, d j) hσ) (MixedCross.sign lift R) β
        sub.action tgt.action) := by
  let := (fieldData F E).topology
  obtain ⟨k,w⟩ := res.presentedSwap hat uP hP
  have z := iso.dualOfSwap low uQ (g.support h₀ hb) j
  obtain ⟨y,x,j₀,hj₀⟩ := g.comparisons h₀ op he ha hb h f hP w z
  obtain ⟨ext,ι,hj,hs⟩ := r.family (g.familySequence h₀ ha f hg hP hM) hc lift sub tgt
    (g.standardProduct h₀ ha f hg hP hM) ex ez ha hb h he h₀ hat.rep low.rep B y x j₀ hj₀
  exact ⟨j₀,ι,ext,hj,hs⟩

end SegmentRow
end Langlands.Endoscopy.CoTempered.MixedOperators
