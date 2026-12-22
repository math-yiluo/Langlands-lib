import Langlands.Endoscopy.CoTempered.RationalTerminalOpposite
import Langlands.Representation.Aubert.Twisted.OppositeNaturality

/-! # Rational opposite induction on two exchanged supports -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped CategoryTheory.MonObj
universe u v a b

namespace Langlands.Endoscopy.CoTempered.RationalRealization
open GroupScheme Langlands.Endoscopy.Classification Aubert.General Aubert.General.RationalPointFamily
  Aubert.Twisted Aubert.Twisted.IndexTwo

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {K : OpenSubgroup G} {M : Subgroup G}

/-- A common rational chart for the restrictions of two parabolics of the full group. -/
structure OppositeChart (E : RationalRealization F K.toSubgroup)
    (R Q : IndexTwo.Parabolic K M) where
  s : Finset E.chart.Roots
  ζ : cocharacterLattice E.chart.T
  standard : IsStandardCocharacter E.chart.i E.chart.ν (rootSet E.chart.i E.chart.ν s) ζ
  pointP : ∀ y, y ∈ parabolic E.chart.i E.chart.ν s ↔ (E.equiv y).val ∈ R.P
  pointM : ∀ y, y ∈ levi E.chart.i E.chart.ν s ↔ (E.equiv y).val ∈ M
  pointU : ∀ y, y ∈ unipotent E.chart.i E.chart.ν s ↔ (E.equiv y).val ∈ R.U
  pointQ : ∀ y, y ∈ oppositeParabolic E.chart.i ζ ↔ (E.equiv y).val ∈ Q.P
  pointV : ∀ y, y ∈ oppositeUnipotent E.chart.i ζ ↔ (E.equiv y).val ∈ Q.U

namespace OppositeChart

variable {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q)

/-- The two connected inductions use the actual restricted decompositions. -/
def data : E.OppositeParabolicData where
  K := P.s
  ζ := P.ζ
  standard := P.standard
  P := R.P.subgroupOf K.toSubgroup
  M := M.subgroupOf K.toSubgroup
  U := R.U.subgroupOf K.toSubgroup
  oppositeP := Q.P.subgroupOf K.toSubgroup
  oppositeU := Q.U.subgroupOf K.toSubgroup
  decomp := R.dec₀
  closed := R.closed.preimage continuous_subtype_val
  oppositeDecomp := Q.dec₀
  oppositeClosed := Q.closed.preimage continuous_subtype_val
  pointP := P.pointP
  pointM := P.pointM
  pointU := P.pointU
  pointOppositeP := P.pointQ
  pointOppositeU := P.pointV

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {D : IndexTwo K.toSubgroup} {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (t : ℕ)

section Inside
variable (hM : M ≤ K.toSubgroup)

/-- The full Levi is already connected. -/
abbrev insideLevi := P.data.realizeLevi (subgroupOfContinuousEquiv hM)

abbrev insideRank := P.data.inductionRank.{u,v} (subgroupOfContinuousEquiv hM) t

private def liftInside {Idx : Type u} [Fintype Idx] [LinearOrder Idx]
    (T : D.TerminalData Idx) (k : ℕ) {Z : Type a} [Category.{b} Z]
    (V : Z ⥤ SmoothRep.{0,u,max (u+1) v} ℂ M)
    (J : SmoothRep.{0,u,max (u+1) v} ℂ M ⥤ SmoothRep.{0,u,max (u+1) v} ℂ M)
    (e : V ⋙ SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv hM) ⋙
        normalizedInductionFunctor R.dec₀ (R.closed.preimage continuous_subtype_val) ⋙
        T.connected.{u,u,max (u+1) v} k ≅
      V ⋙ J ⋙ SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv hM) ⋙
        normalizedInductionFunctor Q.dec₀ (Q.closed.preimage continuous_subtype_val)) :
    V ⋙ normalizedInductionFunctor R.dec R.closed ⋙ T.fullFunctor.{u,u,max (u+1) v} k ≅
      V ⋙ J ⋙ normalizedInductionFunctor Q.dec Q.closed :=
  NatIso.ofComponents
    (fun z => R.oppositeInside.{u,u,max (u+1) v} Q T k hM (V.obj z) (J.obj (V.obj z)) (e.app z))
    (fun {x y} f => R.oppositeInside_natural.{u,u,max (u+1) v} Q T k hM
      (A := V.obj x) (A' := V.obj y) (X := J.obj (V.obj x)) (X' := J.obj (V.obj y))
      (e.app x) (e.app y) (V.map f) (J.map (V.map f)) (e.hom.naturality f))

/-- Both supports of a connected parabolic, naturally for all maps of coefficients
of the indicated rank. -/
def insideIso (h : RationalAubertOppositeInductionStatement.{u,v}) :
    (P.insideRank.{u,v} t hM).ι ⋙ normalizedInductionFunctor R.dec R.closed ⋙
        C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t) ≅
      (P.insideRank.{u,v} t hM).ι ⋙ (P.insideLevi hM).aubertFunctor ⋙
        normalizedInductionFunctor Q.dec Q.closed :=
  liftInside (R := R) (Q := Q) hM C (Fintype.card E.chart.Roots - t)
    (P.insideRank.{u,v} t hM).ι (P.insideLevi hM).aubertFunctor
    (P.data.terminalOpposite (subgroupOfContinuousEquiv hM) m t h)

end Inside

/-- Coefficients on the connected part of the full Levi. -/
abbrev pairLevi := P.data.realizeLevi (leviIntersection K.toSubgroup M)

abbrev pairRank (l : ℕ) := P.data.twoRanks.{u,v} (leviIntersection K.toSubgroup M) t l

variable [LocallyCompactSpace (K.toSubgroup.subgroupOf M)]
    [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    (hε : D.ε ∈ M) {L : (D.levi M hε).TerminalData P.pairLevi.chart.Roots}
    (n : P.pairLevi.Matches L.family) (l : ℕ)

/-- An arbitrary family of Levi representations with exchanged supports and maps
preserving the chosen first summands. Only those summands need the rank tests. -/
def pairIso (h : RationalAubertOppositeInductionStatement.{u,v})
    {Z : Type a} [Category.{b} Z] (V : Z ⥤ SmoothRep.{0,u,max (u+1) v} ℂ M)
    (W : Z ⥤ SmoothRep.{0,u,max (u+1) v} ℂ (K.toSubgroup.subgroupOf M))
    (r : ∀ z, P.pairRank.{u,v} t l (W.obj z))
    (S : ∀ z, (D.levi M hε).SupportModel (V.obj z).representation (W.obj z).representation)
    (hs : ∀ {z z'} (f : z ⟶ z') (x : W.obj z),
      SmoothRep.hom (V.map f) ((S z).inc x) = (S z').inc (SmoothRep.hom (W.map f) x)) :
    V ⋙ normalizedInductionFunctor R.dec R.closed ⋙
        C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t) ≅
      V ⋙ L.fullFunctor.{u,u,max (u+1) v} (Fintype.card P.pairLevi.chart.Roots - l) ⋙
        normalizedInductionFunctor Q.dec Q.closed :=
  R.oppositePairIso Q C (Fintype.card E.chart.Roots - t) hε L
    (Fintype.card P.pairLevi.chart.Roots - l) V W S hs
    (Functor.isoWhiskerLeft ((P.pairRank t l).lift W r)
      (P.data.terminalOppositeTerminal (leviIntersection K.toSubgroup M) m t n l h))

/-- A nonzero proper subrepresentation of an irreducible's restriction supplies
the exchanged supports without an auxiliary splitting. -/
def restrictionIso (h : RationalAubertOppositeInductionStatement.{u,v})
    {A : SmoothRep.{0,u,max (u+1) v} ℂ M} (hA : A.IsIrreducible)
    (S : Subrepresentation (A.representation.comp (K.toSubgroup.subgroupOf M).subtype))
    (hn : S ≠ ⊥) (hp : S ≠ ⊤)
    (r : P.pairRank.{u,v} t l (firstObject (A := A) S)) :
    (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj (R.ind A) ≅
      Q.ind ((L.fullFunctor.{u,u,max (u+1) v} (Fintype.card P.pairLevi.chart.Roots - l)).obj A) :=
  R.oppositeRestriction Q C (Fintype.card E.chart.Roots - t) hε L
    (Fintype.card P.pairLevi.chart.Roots - l) hA S hn hp
    ((P.data.terminalOppositeTerminal (leviIntersection K.toSubgroup M) m t n l h).app
      ⟨firstObject (A := A) S,r⟩)

end OppositeChart
end Langlands.Endoscopy.CoTempered.RationalRealization
