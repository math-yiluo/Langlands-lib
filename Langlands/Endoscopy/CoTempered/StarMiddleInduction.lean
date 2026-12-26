import Langlands.Endoscopy.CoTempered.StarCoarseSeries
import Langlands.Group.GL.LocalFieldTopology

/-! # Induction in the middle geometric term -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open StarTableQuotient StarGeometricProjection MixedProductTensor
universe t v k i g r o u

namespace TableLevi
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' M : B.C.G} {n : ℕ} (P : TableLevi B E H' M n)

/-- The outside general linear group times the lower parabolic. -/
abbrev middleParabolic := (⊤ : Subgroup (GeneralLinear n E)).prod P.P

/-- The lower parabolic coordinate. -/
def inside : P.middleParabolic →* P.P :=
  (MonoidHom.snd _ _).comp ((⊤ : Subgroup (GeneralLinear n E)).prodEquiv P.P).toMonoidHom

theorem continuous_inside : Continuous P.inside :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.property.2)

/-- Send $(z,p)$ with Levi projection $(y,m)$ of $p$ to $(y,(z,m))$, using
`P.equiv` for the inner pair in the source and target. -/
def middleProjection : P.middleParabolic →* GeneralLinear n E × P.M :=
  let l := P.equiv.toMonoidHom.comp (P.decomp.projection.comp P.inside)
  let z := (MonoidHom.fst _ _).comp P.middleParabolic.subtype
  ((MonoidHom.fst _ _).comp l).prod
    (P.equiv.symm.toMonoidHom.comp (z.prod ((MonoidHom.snd _ _).comp l)))

/-- Only the lower parabolic contributes a half modulus. -/
def middleCharacter : Induction.SmoothCharacter ℂ P.middleParabolic :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H')
  let c := inductionCharacter P.U P.P P.closed P.decomp.le_normalizer
  ⟨c.toMonoidHom.comp P.inside, c.isOpen_ker.preimage P.continuous_inside⟩

/-- Coefficients on the product parabolic, including its normalizing character. -/
def middleCoefficients (Y : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) :
    SmoothRep.{0,g,r} ℂ P.M ⥤ Rep.{r} ℂ P.middleParabolic :=
  ((Functor.const _).obj Y).prod' (𝟭 _) ⋙ externalFunctor ⋙ SmoothRep.toRep ⋙
    Rep.resFunctor P.middleProjection ⋙ P.middleCharacter.twistFunctor

/-- Normalized smooth induction with the outside factor retained, transported
back to the upper Levi. -/
def middleFunctor [IsTopologicalGroup (GeneralLinear n E)] (L : TableLevi B E H H' n)
    (Y : SmoothRep.{0,u,r} ℂ (GeneralLinear n E)) :
    SmoothRep.{0,g,r} ℂ P.M ⥤ SmoothRep.{0,g,max g u r} ℂ L.M :=
  P.middleCoefficients Y ⋙ Induction.smoothInductionFunctor P.middleParabolic ⋙
    pullbackFunctor L.equiv.toMonoidHom L.equiv.continuous

end TableLevi

/-- The concrete middle functor is exact and acts on external tensors by
inducing the residual factor against the fixed general linear representation. -/
def StarMiddleInductionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {H H' M : B.C.G} {n : ℕ} (L : TableLevi B E H H' n) (P : TableLevi B E H' M n)
      (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E)),
      IsClosed (P.P : Set (B.Y.group H').X) → Continuous P.decomp.projection →
      CompactSpace (Induction.LeftQuotient P.P) →
      (P.middleFunctor L Y).PreservesZeroMorphisms ∧
      Derivative.Mirabolic.MapsShortExactIntertwiners (P.middleFunctor L Y) ∧
      ∀ (Z : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E)) (q : B.S.Irr M),
        Nonempty (((P.middleFunctor L Y).obj ((P.tensorLeft Z).obj
          ((B.Y.group M).model q))).representation.Equiv
            (tensor L Z (TableLevi.induced.{t,v,k,i,g,max u r,o,u} P Y q)))

end Langlands.Endoscopy.CoTempered
