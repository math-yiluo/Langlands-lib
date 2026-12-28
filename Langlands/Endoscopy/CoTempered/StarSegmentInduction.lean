import Langlands.Endoscopy.CoTempered.StarSegmentMiddle
import Langlands.Endoscopy.CoTempered.StarMiddleImage

/-! # The residual induction functor with distinct GL ranks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection MixedProductTensor
universe t v k i g r o w u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {G H R M : B.C.G} {n : ℕ} (N : TableLevi B E R M n) (m : ℕ)

/-- Retain the outside GL group of rank `m` and induce at rank `n`. -/
abbrev segmentParabolic := (⊤ : Subgroup (GeneralLinear m E)).prod N.P

/-- The projection to the parabolic of the residual group. -/
def segmentInside : N.segmentParabolic m →* N.P :=
  (MonoidHom.snd _ _).comp ((⊤ : Subgroup (GeneralLinear m E)).prodEquiv N.P).toMonoidHom

theorem continuous_segmentInside : Continuous (N.segmentInside m) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.property.2)

/-- Pull back the normalizing character of the residual parabolic. -/
def segmentCharacter : Induction.SmoothCharacter ℂ (N.segmentParabolic m) :=
  letI := LocalGroup.isNonarchimedean (B.Y.group R)
  let c := inductionCharacter N.U N.P N.closed N.decomp.le_normalizer
  ⟨c.toMonoidHom.comp (N.segmentInside m), c.isOpen_ker.preimage (N.continuous_segmentInside m)⟩

variable {m} (P : TableLevi B E H M m)

/-- For `p` with Levi projection `(y,h)` at `N`, send `(z,p)` to
`(y,(z,h))`, reading the second pair in the coordinates of `P`. -/
def segmentProjection : N.segmentParabolic m →* GeneralLinear n E × P.M :=
  let l := N.equiv.toMonoidHom.comp (N.decomp.projection.comp (N.segmentInside m))
  let z := (MonoidHom.fst _ _).comp (N.segmentParabolic m).subtype
  ((MonoidHom.fst _ _).comp l).prod
    (P.equiv.symm.toMonoidHom.comp (z.prod ((MonoidHom.snd _ _).comp l)))

/-- The inducing coefficient functor on the product parabolic. -/
def segmentCoefficients (S : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) :
    SmoothRep.{0,g,r} ℂ P.M ⥤ Rep.{r} ℂ (N.segmentParabolic m) :=
  ((Functor.const _).obj S).prod' (𝟭 _) ⋙ externalFunctor ⋙ SmoothRep.toRep ⋙
    Rep.resFunctor (N.segmentProjection P) ⋙ (N.segmentCharacter m).twistFunctor

/-- Induce in the residual coordinate and pull back to the output Levi. -/
def segmentFunctor [IsTopologicalGroup (GeneralLinear m E)] (L : TableLevi B E G R m)
    (S : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) :
    SmoothRep.{0,g,r} ℂ P.M ⥤ SmoothRep.{0,g,max g u r} ℂ L.M :=
  N.segmentCoefficients P S ⋙ Induction.smoothInductionFunctor (N.segmentParabolic m) ⋙
    pullbackFunctor L.equiv.toMonoidHom L.equiv.continuous

end TableLevi

/-- An actual grade given by residual induction has the required exact
image description, with no restriction on the ratio of the two ranks. -/
def StarSegmentInductionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {W : Type w} (D : TableJacquetData B E W) (ρ : W) {G H R M : B.C.G} {n : ℕ}
      (N : TableLevi B E R M n) (P : TableLevi B E H M (D.rank ρ))
      (L : TableLevi B E G R (D.rank ρ)) (b : B.S.Irr H)
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E)) (C : Rep.{max g u r} ℂ L.M),
      D.levi H (D.rank ρ) M = some P → D.levi R n M = some N →
      N.InductionTopology → Jacquet.Localization.IsLimitOfCompactSubgroups P.U →
      (jacquet P ((B.Y.group H).model b)).IsAdmissible →
      (∃ jac, D.Actual jac) →
      Nonempty (((N.segmentFunctor P L S).obj (jacquet P ((B.Y.group H).model b))).representation.Equiv
        C.ρ) → TableJacquetData.SegmentImage.{t,v,k,i,g,max u r,o,w,u} D ρ L b S C

end Langlands.Endoscopy.CoTempered
