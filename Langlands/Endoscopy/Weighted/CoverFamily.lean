import Langlands.Endoscopy.Weighted.CoverTransport

/-! # Simultaneous orbit measures for the surviving classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {X₀ : Cv.Representatives.{u,v,w,k}}
  {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,u,e,l} F} {q : Q.L.rows.regular}
  (S : SurvivingClasses Q q J)
  (B₀ : Alignment X₀ (Q := Q) (J := J)) (y : Fin n) (x : J y)

attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

/-- Data on the original orbit before choosing any measures on the cover. -/
structure ClassChart where
  Y : Space P.D
  regular : RegularTorus Y
  orbit : OrbitMeasure (groupHaar C.model) (stabilizer (rationalPoints P.D) Y)
  r : (B₀.R y).R →* rationalPoints P.D
  lifts : Lifts B₀ y x r Y

namespace ClassChart

variable {B₀ y x}

/-- Insert one of the representatives above this rational class. -/
def atRep (R : ClassChart B₀ y x) (c : (B₀.R y).orbit x) : OrbitChart C.model where
  Y := R.Y
  regular := R.regular
  m := R.orbit
  a := (RefinedUnit.rep R.r (B₀.R y).π ((B₀.R y).X x) c).val

variable (R : ∀ y x, ClassChart B₀ y x)

/-- Equality is tested on the original subgroup measures after conjugation
into the common group. No measure on the cover occurs in this condition. -/
def Agrees : Prop := ∀ y x c y' x' c', label B₀ y x c = label B₀ y' x' c' →
  ((R y x).atRep c).volume = ((R y' x').atRep c').volume

/-- Normalization for every representative using one covering measure per label. -/
def Normalized (m : ∀ j, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image j))) : Prop :=
  ∀ y x c, NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map (Cv.πD ≫ Cv.d))
    (stabilizer (rationalPoints P.D) (R y x).Y)
    (stabilizer (rationalPoints Cv.cover) (X₀.image (label B₀ y x c)))
    ((R y x).atRep c).a (R y x).orbit.ν (m (label B₀ y x c)).ν

variable (hp : CoverLieProjectionStatement.{u}) (hr : CoverReductionStatement.{u})
  (ht : CoverTorusMeasuresStatement.{u})

include hp hr ht in
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
/-- Choose the orbit measures simultaneously. A single twist covers every
label, and the conjugated volume condition transports the choice to all twists. -/
theorem choose_measures (D : Cv.TorusModel) (pos : 0 < n) (hag : Agrees R) :
    ∃ m : ∀ j, OrbitMeasure (groupHaar D.S) (stabilizer (rationalPoints Cv.cover) (X₀.image j)),
      Normalized R m := by
  have : CharZero F := T.charZero
  have : Smooth Cv.cover.X.hom := Cv.group.smooth
  obtain ⟨p, hproj⟩ := D.exists_projection hp
  obtain ⟨E⟩ := D.exists_reduction hr
  have point (y : Fin n) (x : J y) (c : (B₀.R y).orbit x) :
      X₀.image (label B₀ y x c) = p (((R y x).atRep c).a⁻¹ • (R y x).Y) :=
    chart_point B₀ y x (R y x).r (R y x).Y hproj (R y x).lifts c
  let y₀ : Fin n := ⟨0, pos⟩
  have atLabel (k : X₀.I) : ∃ m : OrbitMeasure (groupHaar D.S)
      (stabilizer (rationalPoints Cv.cover) (X₀.image k)),
      ∀ y x c, k = label B₀ y x c →
        NormalizedHaar.{u,u,u,u,u,u} (rationalPoints.map (Cv.πD ≫ Cv.d))
          (stabilizer (rationalPoints P.D) (R y x).Y)
          (stabilizer (rationalPoints Cv.cover) (X₀.image k))
          ((R y x).atRep c).a (R y x).orbit.ν m.ν := by
    obtain ⟨⟨x₀,c₀⟩, hk⟩ := (B₀.index y₀).surjective k
    change label B₀ y₀ x₀ c₀ = k at hk
    have hx : RegularTorus (X₀.image k) := ⟨X₀.regular k, (X₀.toral k).2⟩
    obtain ⟨m, hm⟩ := ((R y₀ x₀).atRep c₀).common E ht hproj Cv.isCover.isConnectedReductive
      Cv.group D.reductive P.bound (X₀.image k) hx
      ((congrArg X₀.image hk.symm).trans (point y₀ x₀ c₀))
    refine ⟨m, fun y x c h => hm ((R y x).atRep c) ?_ ?_⟩
    · exact (congrArg X₀.image h).trans (point y x c)
    · exact hag y₀ x₀ c₀ y x c (hk.trans h)
  choose m hm using atLabel
  exact ⟨m, fun y x c => hm _ y x c rfl⟩

include S hp hr ht in
set_option maxHeartbeats 750000 in
/-- On a nonempty family of twists the same covering measures also give
all the face comparisons, for the given system of heights. -/
theorem choose_faces (W : Z.Heights) (hag : Agrees R) :
    ∃ m : ∀ j, OrbitMeasure (groupHaar D.S) (stabilizer (rationalPoints Cv.cover) (X₀.image j)),
      Normalized R m ∧ Nonempty (W.Measures X₀ m) := by
  obtain ⟨m, hm⟩ := choose_measures R hp hr ht D S.pos hag
  exact ⟨m, hm, W.exists_measures X₀ m⟩

end ClassChart
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
