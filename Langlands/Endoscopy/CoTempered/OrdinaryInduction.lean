import Langlands.Endoscopy.CoTempered.AubertInductionModels
import Langlands.Endoscopy.CoTempered.SwapAssembly

/-! # The ordinary piece from opposite induction and deformation -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
universe g r h

namespace OrdinaryInduction
variable {H L : Type h} [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]
    {Q : ObjectProperty (SmoothRep.{0,h,r} ℂ H)} {QL : ObjectProperty (SmoothRep.{0,h,r} ℂ L)}
    {D : Q.FullSubcategory ⥤ Q.FullSubcategory} {J : QL.FullSubcategory ⥤ Q.FullSubcategory}
    {W V : Q.FullSubcategory}

/-- Opposite induction and chosen models of the inducing representations.
The isomorphisms `f` and `f'` are the two Levi extensions. -/
structure Coefficients (D : Q.FullSubcategory ⥤ Q.FullSubcategory)
    (J : QL.FullSubcategory ⥤ Q.FullSubcategory) (W : Q.FullSubcategory) where
  I : QL.FullSubcategory ⥤ Q.FullSubcategory
  DL : QL.FullSubcategory ⥤ QL.FullSubcategory
  comparison : I ⋙ D ≅ DL ⋙ J
  X : QL.FullSubcategory
  Y : QL.FullSubcategory
  τw : QL.FullSubcategory
  τ : QL.FullSubcategory
  Yt : Q.FullSubcategory
  a : Yt ≅ I.obj X
  b : W ≅ I.obj Y
  u : DL.obj X ≅ τw
  v : DL.obj Y ≅ τ
  f : X ≅ Y
  f' : τw ≅ τ
  irreducible : τ.obj.IsIrreducible
  countable : Module.rank ℂ τ.obj ≤ Cardinal.aleph0

namespace Coefficients
variable (P : Coefficients D J W) (ι : D.obj W ≅ V)

def extension : P.Yt ≅ W := P.a ≪≫ P.I.mapIso P.f ≪≫ P.b.symm

def middle : D.obj P.Yt ≅ J.obj P.τw := inducedDualModelIso P.comparison P.a P.u

def target : V ≅ J.obj P.τ := inducedDualTargetIso P.comparison ι P.b P.v

/-- Remove the two extensions from the actual endomorphisms before
comparing the unextended maps in a common deformation. -/
def Regular (R : W ⟶ W) (A : V ⟶ V) : Prop :=
  R ≠ 0 ∧ A ≠ 0 ∧ Nonempty (Deformation
    (dualMap D ι P.middle (R ≫ P.extension.inv)).hom
    (A ≫ (P.target ι).hom ≫ J.map P.f'.inv).hom)

end Coefficients
end OrdinaryInduction
open OrdinaryInduction

set_option maxHeartbeats 1600000 in
/-- A single opposite-induction comparison constructs the ordinary piece.
For the full group the same data construct the descending operator model. -/
def OrdinaryInductionStatement : Prop :=
  (∀ {G : Type g} [Group G]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {A : ρ.IntertwiningMap ρ} {R : σ.IntertwiningMap σ}
    (M : AubertModel.{g,r,h} ρ A σ R) (P : Coefficients M.D M.I M.tempered),
      P.Regular M.ι M.temperedOperator M.operator → Nonempty M.Ordinary) ∧
  ∀ {G L : Type g} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,g,r} ℂ L)}
    (D : (SmoothRep.finiteLengthProperty.{g,r} G).FullSubcategory ⥤
      (SmoothRep.finiteLengthProperty.{g,r} G).FullSubcategory) [D.Additive] [D.Linear ℂ] [D.Faithful]
    (J : QL.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{g,r} G).FullSubcategory)
    [J.Additive] [J.Linear ℂ] (W V : (SmoothRep.finiteLengthProperty.{g,r} G).FullSubcategory)
    (ι : D.obj W ≅ V) (R : W ⟶ W) (A : V ⟶ V), Function.Bijective (SmoothRep.hom R.hom) →
    ∀ P : Coefficients D J W, P.Regular ι R A →
      ∃ M : AubertModel.{g,r,g} V.obj.representation (SmoothRep.hom A.hom)
          W.obj.representation (SmoothRep.hom R.hom),
        M.Descent ∧ Nonempty M.Ordinary

end Langlands.Endoscopy.CoTempered
