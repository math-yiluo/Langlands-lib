import Langlands.Endoscopy.CoTempered.RationalTerminalRank
import Langlands.Endoscopy.CoTempered.RationalAubertOppositeInductionTransfer

/-! # Terminal comparison with opposite induction in rational coordinates -/

noncomputable section
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v
namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeParabolicData
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {R : RationalRealization F G} (P : OppositeParabolicData R)
    {Z : Type u} [Group Z] [TopologicalSpace Z] (e : P.M ≃ₜ* Z)

/-- Use the standard Levi scheme with the induced torus and the same cocharacter. -/
def leviChart : LocalGroup.RationalChart F where
  G := Standard.leviScheme R.chart.i R.chart.ν (rootSet R.chart.i R.chart.ν P.K)
  reductive := aubertLeviScheme_isConnectedReductive R.chart.reductive R.chart.i R.chart.ν
    R.chart.maximal R.chart.generic P.K
  T := R.chart.T
  i := leviAubertTorus R.chart.reductive R.chart.i R.chart.ν P.K
  maximal := leviAubertTorus_isMaximalSplitTorus R.chart.reductive R.chart.i R.chart.ν
    R.chart.maximal P.K
  ν := R.chart.ν
  generic := leviAubertTorus_isGenericCocharacter R.chart.reductive R.chart.i R.chart.ν
    R.chart.maximal R.chart.generic P.K

/-- Use any equivalent concrete model of the connected Levi, for example the
intersection taken inside the full Levi. -/
def realizeLevi : RationalRealization F Z where
  chart := P.leviChart
  equiv :=
    letI : TopologicalSpace (Standard.leviScheme R.chart.i R.chart.ν
      (rootSet R.chart.i R.chart.ν P.K)).rationalPoints := P.leviChart.top
    ((leviRationalPointHomeomorph R.chart.i R.chart.ν P.K).trans P.leviEquiv).trans e

/-- Use exactly the root order of the standard Levi chart in the connected theorem. -/
abbrev leviDual : SmoothRep.{0,u,max (u+1) v} ℂ P.M ⥤ SmoothRep.{0,u,max (u+1) v} ℂ P.M :=
  letI : LinearOrder P.LeviRoots := P.leviChart.rootOrder
  P.leviAubertFunctor.{u,v}

private def insertInverse {A B : Type*} [Category A] [Category B] (E : A ≌ B) (D : B ⥤ B) :
    E.functor ⋙ D ≅ (E.functor ⋙ D ⋙ E.inverse) ⋙ E.functor :=
  (E.functor ⋙ D).rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft (E.functor ⋙ D) E.counitIso.symm

private theorem pullback_trans_functor {A B T : Type u} [Group A] [Group B] [Group T]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T] (a : A ≃ₜ* B) (b : B ≃ₜ* T) :
    SmoothRep.pullbackFunctor.{u,u,v} (a.trans b) =
      SmoothRep.pullbackFunctor b ⋙ SmoothRep.pullbackFunctor a := rfl

private theorem regroup {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    (i : A ⥤ B) (j : B ⥤ C) (k : C ⥤ D) (d : D ⥤ D)
    (k' : D ⥤ C) (j' : C ⥤ B) (i' : B ⥤ A) :
    (i ⋙ j ⋙ k) ⋙ d ⋙ (k' ⋙ j') ⋙ i' = i ⋙ (j ⋙ (k ⋙ d ⋙ k') ⋙ j') ⋙ i' := rfl

theorem realizeLevi_functor :
    (P.realizeLevi e).aubertFunctor.{u,v} =
      SmoothRep.pullbackFunctor e ⋙ P.leviDual.{u,v} ⋙ SmoothRep.pullbackFunctor e.symm := by
  let top : TopologicalSpace (Standard.leviScheme R.chart.i R.chart.ν
    (rootSet R.chart.i R.chart.ν P.K)).rationalPoints := P.leviChart.top
  let a := leviRationalPointHomeomorph R.chart.i R.chart.ν P.K
  let b := P.leviEquiv
  change SmoothRep.pullbackFunctor ((a.trans b).trans e) ⋙ P.leviChart.aubertFunctor.{u,v} ⋙
    SmoothRep.pullbackFunctor (e.symm.trans (b.symm.trans a.symm)) = _
  erw [pullback_trans_functor, pullback_trans_functor a b, pullback_trans_functor e.symm,
    pullback_trans_functor b.symm a.symm]
  have mid : P.leviDual.{u,v} = SmoothRep.pullbackFunctor b ⋙
      (SmoothRep.pullbackFunctor a ⋙ P.leviChart.aubertFunctor.{u,v} ⋙
        SmoothRep.pullbackFunctor a.symm) ⋙ SmoothRep.pullbackFunctor b.symm := by
    unfold leviDual leviAubertFunctor rationalLeviAubertFunctor
    rfl
  erw [mid]
  exact regroup _ _ _ _ _ _ _

/-- Transfer the connected Levi functor to the chosen coordinates on the coefficients. -/
def leviTransport :
    SmoothRep.pullbackFunctor e ⋙ P.leviDual.{u,v} ≅
      (P.realizeLevi e).aubertFunctor.{u,v} ⋙ SmoothRep.pullbackFunctor e :=
  insertInverse (SmoothRep.pullbackEquivalence e) P.leviDual.{u,v} ≪≫
    Functor.isoWhiskerRight (eqToIso (P.realizeLevi_functor e).symm) (SmoothRep.pullbackFunctor e)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {C : Aubert.General.Complex.ParabolicFamily R.chart.Roots G}
    (m : R.Matches C) (t : ℕ)

/-- The finite-length coefficients whose connected induction has rank `t`. -/
def inductionRank : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z) :=
  fun A => A.HasFiniteLength ∧ R.rankProperty.{u,v} t (P.inductionFunctor.obj (SmoothRep.pullback e A))

section
variable {A B H : Type*} [Category A] [Category B] [Category H]
    (I J : B ⥤ H) (p : A ⥤ B) (D : H ⥤ H) (L : A ⥤ A)

private def changeLevi (M : B ⥤ B) (U : ObjectProperty A) (V : ObjectProperty B)
    (hp : ∀ X, U X → V (p.obj X)) (a : V.ι ⋙ I ⋙ D ≅ V.ι ⋙ M ⋙ J)
    (b : p ⋙ M ≅ L ⋙ p) : U.ι ⋙ p ⋙ I ⋙ D ≅ U.ι ⋙ L ⋙ p ⋙ J :=
  Functor.isoWhiskerLeft (V.lift (U.ι ⋙ p) (fun X => hp _ X.property)) a ≪≫
    Functor.isoWhiskerLeft U.ι (Functor.isoWhiskerRight b J)

private def changeAmbient (T : H ⥤ H) (U : ObjectProperty A) (V : ObjectProperty H)
    (hp : ∀ X, U X → V (I.obj (p.obj X))) (a : V.ι ⋙ T ≅ V.ι ⋙ D)
    (b : U.ι ⋙ p ⋙ I ⋙ D ≅ U.ι ⋙ L ⋙ p ⋙ J) :
    U.ι ⋙ p ⋙ I ⋙ T ≅ U.ι ⋙ L ⋙ p ⋙ J :=
  Functor.isoWhiskerLeft (V.lift (U.ι ⋙ p ⋙ I) (fun X => hp _ X.property)) a ≪≫ b

private def changeBoth (T : A ⥤ A) (U V W : ObjectProperty A)
    (hV : ∀ X, U X → V X) (hW : ∀ X, U X → W X)
    (a : V.ι ⋙ p ⋙ I ⋙ D ≅ V.ι ⋙ L ⋙ p ⋙ J) (b : W.ι ⋙ T ≅ W.ι ⋙ L) :
    U.ι ⋙ p ⋙ I ⋙ D ≅ U.ι ⋙ T ⋙ p ⋙ J :=
  Functor.isoWhiskerLeft (V.lift U.ι (fun X => hV _ X.property)) a ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (W.lift U.ι (fun X => hW _ X.property)) b.symm)
      (p ⋙ J)
end

/-- The connected opposite-induction comparison, followed by the change of Levi model. -/
def oppositeOnRank (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (P.inductionRank.{u,v} e t).ι ⋙ SmoothRep.pullbackFunctor e ⋙
        P.inductionFunctor ⋙ R.aubertFunctor ≅
      (P.inductionRank.{u,v} e t).ι ⋙ (P.realizeLevi e).aubertFunctor ⋙
        SmoothRep.pullbackFunctor e ⋙ P.oppositeInductionFunctor :=
  letI : LinearOrder P.LeviRoots := P.leviChart.rootOrder
  changeLevi P.inductionFunctor.{u,v} P.oppositeInductionFunctor (SmoothRep.pullbackFunctor e)
    R.aubertFunctor (P.realizeLevi e).aubertFunctor P.leviDual (P.inductionRank e t)
    (SmoothRep.finiteLengthProperty P.M)
    (fun A hA => SmoothRep.pullbackFunctor_preservesFiniteLength e A hA.1)
    (P.oppositeInductionIso h) (P.leviTransport e)

/-- The terminal quotient of the connected induction, with the rational dual
of the coefficient in the target. -/
def terminalOpposite (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (P.inductionRank.{u,v} e t).ι ⋙ SmoothRep.pullbackFunctor e ⋙
        P.inductionFunctor ⋙ C.terminal (Fintype.card R.chart.Roots - t) ≅
      (P.inductionRank.{u,v} e t).ι ⋙ (P.realizeLevi e).aubertFunctor ⋙
        SmoothRep.pullbackFunctor e ⋙ P.oppositeInductionFunctor :=
  changeAmbient P.inductionFunctor.{u,v} P.oppositeInductionFunctor (SmoothRep.pullbackFunctor e)
    R.aubertFunctor (P.realizeLevi e).aubertFunctor (C.terminal (Fintype.card R.chart.Roots - t))
    (P.inductionRank e t) (R.rankProperty t) (fun _ hA => hA.2) (m.rankIso t) (P.oppositeOnRank e t h)

/-- Simultaneously fix the rank on the connected Levi and on the induced object. -/
def twoRanks (l : ℕ) : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ Z) :=
  fun A => P.inductionRank.{u,v} e t A ∧ (P.realizeLevi e).rankProperty l A

variable [LocallyCompactSpace Z] [NonarchimedeanGroup Z]
    {B : Aubert.General.Complex.ParabolicFamily (P.realizeLevi e).chart.Roots Z}
    (n : (P.realizeLevi e).Matches B) (l : ℕ)

/-- Both sides of the connected comparison expressed by terminal quotients.
The two cardinalities refer to the root systems of their respective groups. -/
def terminalOppositeTerminal (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (P.twoRanks.{u,v} e t l).ι ⋙ SmoothRep.pullbackFunctor e ⋙ P.inductionFunctor ⋙
        C.terminal (Fintype.card R.chart.Roots - t) ≅
      (P.twoRanks.{u,v} e t l).ι ⋙ B.terminal (Fintype.card (P.realizeLevi e).chart.Roots - l) ⋙
        SmoothRep.pullbackFunctor e ⋙ P.oppositeInductionFunctor :=
  changeBoth P.inductionFunctor.{u,v} P.oppositeInductionFunctor (SmoothRep.pullbackFunctor e)
    (C.terminal (Fintype.card R.chart.Roots - t)) (P.realizeLevi e).aubertFunctor
    (B.terminal (Fintype.card (P.realizeLevi e).chart.Roots - l)) (P.twoRanks e t l)
    (P.inductionRank e t) ((P.realizeLevi e).rankProperty l) (fun _ hA => hA.1)
    (fun _ hA => hA.2) (P.terminalOpposite e m t h) (n.rankIso l)

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeParabolicData
