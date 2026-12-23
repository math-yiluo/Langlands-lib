import Langlands.Endoscopy.Weighted.CoveringLevi.MatchedExpansion
import Langlands.Endoscopy.Weighted.CoverOriginal
import Langlands.Endoscopy.Weighted.ShiftedRefinement

/-! # Pinned alignment and shifted classes for a covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  {W : Z.Heights} {m : ∀ c, OrbitMeasure (groupHaar D.S)
    (stabilizer (rationalPoints Cv.cover) (X₀.image c))}

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

/-- The identification of the common covering Levi with the pinned
    group is a group scheme isomorphism, shared by all faces. -/
structure PinnedAlignment (S : SurvivingClasses Q q J) (B₀ : Alignment X₀ (Q := Q) (J := J))
    (Δ : PinnedLieTarget M₀ Y₀ T₀) where
  iso : Cv.leviSc ≅ M₀.group
  group : ∀ y, (B₀.R y).S ≃* rationalPoints Cv.leviSc
  action : ∀ y (g : (B₀.R y).S) v, B₀.incl y ((B₀.R y).π g • v) = group y g • B₀.incl y v
  matched : ∀ y, MatchedExpansion S y (B₀.R y) (B₀.levi y)
  transport : ∀ y, LieOrbitFactor.Transport (matched y).E.orbit Δ.orbit
  character : ∀ y, Δ.CharacterTransport (matched y).E (transport y)
  compatible : ∀ y v, (extend (SeparableClosure F) M₀.group
    (Lie.targetMapLieHom iso.hom F (B₀.incl y v))).val = (transport y).point ((matched y).f v)
  restriction : B₀.ω.comp Q.M.subtype = Q.L.ω
  neutral : Q.L.NeutralConjugacy

namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)

def vector : Space Cv.leviSc ↪ Space M₀.group where
  toFun := Lie.targetMapLieHom R.iso.hom F
  inj' := by
    have : IsIso R.iso.hom.hom.hom := (Grp.forget _).map_isIso R.iso.hom
    exact Lie.targetMapLinear_injective R.iso.hom F

/-- One contributing shifted class, expressed in the coordinates of the
    refinement. Its barred pinning realizes the barred diagram action. -/
structure ShiftedMatch (y : Fin n) where
  shift : ShiftedClass M₀ Y₀
  point : shift.I.point (shift.L.barredPoint shift.u shift.v) = Δ.m.coverPoint
  presentation : shift.Presentation (B₀.R y) (fun z => R.vector (B₀.incl y z))
  identify : shift.h.datum.datum.Aut ≃* Δ.H.datum.Aut
  barred : ∀ σ : Gal(SeparableClosure F/F),
    Δ.J.b (σ.restrictNormal Δ.L) = identify (LocalDuality.pinningStar shift.h.pin σ).val

end PinnedAlignment
end Langlands.Endoscopy.Weighted.CoveringLevi
