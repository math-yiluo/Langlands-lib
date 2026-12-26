import Langlands.Endoscopy.CoTempered.OrderedSections
import Langlands.Endoscopy.CoTempered.OrderedCoefficients

/-! # Opposite positions of the two packet parabolics -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily OrderedConnected
universe g r

namespace OrderedPositions
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency.types false

variable {F G H L M : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]

abbrev pull (k : L ≃ₜ* M) (Y : FinRep.{g,r} M) : FinRep.{g,r} L :=
  ⟨SmoothRep.pullback k Y.obj, SmoothRep.pullbackFunctor_preservesFiniteLength k _ Y.property⟩

abbrev space (A : ParabolicModel H M) (Y : FinRep.{g,r} M) :=
  SmoothRep.of (A.ind Y.obj.representation) (Induction.smoothInduced_smooth _ _)

/-- Simultaneous coordinates for the original and opposite inductions. -/
structure Position (E : RationalRealization F G) (e : G ≃ₜ* H)
    (A : ParabolicModel H M) (B : ParabolicModel G L) where
  P : E.OppositeParabolicData
  m : P.M ≃ₜ* L
  k : L ≃ₜ* M
  source : OrderedSections.Chart A e P.decomp P.closed (m.trans k)
  target : OrderedSections.Chart B (ContinuousMulEquiv.refl G) P.oppositeDecomp P.oppositeClosed m

/-- Compare the raw operators after identifying the duals at both ends. -/
def VariesOn (E : RationalRealization F G)
    {W V Y Y' Z Z' : FinRep.{g,r} G} (b : W ≅ Y) (μ : V ≅ Y')
    (s : E.aubertAction.{g,r}.obj Y ≅ Y') (t : E.aubertAction.{g,r}.obj Z ≅ Z')
    (T : W ⟶ Z) (U : V ⟶ Z') : Prop :=
  OrderedCoefficients.Varies.{g,r}
    (dualMap E.aubertAction (E.aubertAction.mapIso b ≪≫ s ≪≫ μ.symm) t T).hom U.hom

variable {E : RationalRealization F G} {e : G ≃ₜ* H}
    {A : ParabolicModel H M} {B : ParabolicModel G L} (D : Position E e A B)
    (Y : FinRep.{g,r} M) (τ : FinRep.{g,r} L)
    {w : A.Lift} {w' : B.Lift}
    (T : ParabolicModel.Operator Y.obj.representation w)
    (U : ParabolicModel.Operator τ.obj.representation w')

namespace Position

def b (s : OrderedSections.Comparison.{g,max (g+1) r} D.source) :
    SmoothRep.pullback e (space A Y) ≅ ((D.P.realizedInductionAction D.m).obj (pull D.k Y)).obj :=
  SmoothRep.mkIso (s.b Y.obj)

def μ (t : OrderedSections.Comparison.{g,max (g+1) r} D.target) :
    space B τ ≅ ((D.P.realizedOppositeInductionAction D.m).obj τ).obj :=
  SmoothRep.mkIso (t.b τ.obj)

def original (s : OrderedSections.Comparison.{g,max (g+1) r} D.source) :
    SmoothRep.pullback e (space A Y) ⟶
      ((D.P.realizedInductionAction D.m).obj (pull D.k (pull w.act.symm Y))).obj :=
  (SmoothRep.pullbackFunctor e).map (SmoothRep.ofHom (A := space A Y)
    (B := space A (pull w.act.symm Y)) T.normalized) ≫ (D.b (pull w.act.symm Y) s).hom

def opposite (t : OrderedSections.Comparison.{g,max (g+1) r} D.target) :
    space B τ ⟶ ((D.P.realizedOppositeInductionAction D.m).obj (pull w'.act.symm τ)).obj :=
  SmoothRep.ofHom (A := space B τ) (B := space B (pull w'.act.symm τ)) U.normalized ≫
    (D.μ (pull w'.act.symm τ) t).hom

/-- The two maps here stop at the translated coefficient, before applying
any extension. The source and target dual identifications can be chosen independently. -/
def Analytic (h : RationalAubertOppositeInductionStatement.{g,r}) : Prop :=
  let X := pull D.k (pull w.act.symm Y)
  let τw := pull w'.act.symm τ
  let DL := (D.P.realizeLevi D.m).aubertAction.{g,r}
  ∃ (s : OrderedSections.Comparison.{g,max (g+1) r} D.source)
    (t : OrderedSections.Comparison.{g,max (g+1) r} D.target)
    (u : DL.obj X ≅ τw) (v : DL.obj (pull D.k Y) ≅ τ),
    ∀ (m : (space A Y).HasFiniteLength) (n : (space B τ).HasFiniteLength),
    let W : FinRep.{g,r} G := pull e ⟨space A Y, m⟩
    let V : FinRep.{g,r} G := ⟨space B τ, n⟩
    let J := D.P.realizedOppositeInductionAction.{g,r} D.m
    let N := D.P.realizedOppositeInductionIso D.m h
    let b : W ≅ (D.P.realizedInductionAction D.m).obj (pull D.k Y) :=
      ObjectProperty.isoMk _ (D.b Y s)
    let μ : V ≅ J.obj τ := ObjectProperty.isoMk _ (D.μ τ t)
    let P : W ⟶ (D.P.realizedInductionAction D.m).obj X :=
      ObjectProperty.homMk (D.original Y T s)
    let Q : V ⟶ J.obj τw := ObjectProperty.homMk (D.opposite τ U t)
    VariesOn E b μ (N.app (pull D.k Y) ≪≫ J.mapIso v) (N.app X ≪≫ J.mapIso u) P Q

end Position
end OrderedPositions
open OrderedPositions

set_option maxHeartbeats 3500000 in
/-- Parabolic charts and one signed Levi identity give the two actual models.
Only the one-block case requires bijectivity and the analytic comparison. -/
def OrderedPositionsStatement : Prop :=
  OrderedSectionsStatement.{g,max (g+1) r} → OrderedCoefficientsStatement.{g,r} →
  ∀ (h : RationalAubertOppositeInductionStatement.{g,r})
    {F G H L M : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
    {E : RationalRealization F G} {e : G ≃ₜ* H}
    {A : ParabolicModel H M} {B : ParabolicModel G L} (D : Position E e A B)
    (Y : FinRep.{g,r} M) (τ : FinRep.{g,r} L)
    {w : A.Lift} {w' : B.Lift}
    (T : ParabolicModel.Operator Y.obj.representation w)
    (U : ParabolicModel.Operator τ.obj.representation w') (one : Prop),
    (D.P.realizeLevi D.m).IsAubertDual (pull D.k Y).obj τ.obj →
    (one → Function.Bijective T.selfMap ∧ Function.Bijective U.selfMap ∧ D.Analytic Y τ T U h) →
    ∃ (m : (space A Y).HasFiniteLength) (n : (space B τ).HasFiniteLength),
      let W : FinRep.{g,r} G := pull e ⟨space A Y, m⟩
      let V : FinRep.{g,r} G := ⟨space B τ, n⟩
      ∃ C : Models E W V, one → C.Regular h
        (ObjectProperty.homMk (SmoothRep.ofHom (pullOperator e T.selfMap)))
        (ObjectProperty.homMk (SmoothRep.ofHom U.selfMap))

end Langlands.Endoscopy.CoTempered
