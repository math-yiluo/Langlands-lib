import Langlands.Endoscopy.Weighted.CoverCellAction
import Langlands.Endoscopy.Weighted.ShiftedRefinement
import Langlands.Endoscopy.Weighted.PinnedInertia
import Langlands.Endoscopy.Weighted.DiagramAdjointFace

/-! # Compact torus transformation on the shifted diagram representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie MulAction
open Nonstandard CentralProjection StableOrbit LieOrbitFactor LieTorusTwist TwistedConjugacy
open GaloisPointComparison LocalDuality Langlands.AlgebraicGeometry.PointTopology LieIntegralChart
open Ramification.Local Langlands.Ngo ClassFieldTheory.Local
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open LocalGalois LocalGalois.Separable

namespace PinnedLieTarget

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)

/-- The adjoint quotient, standard Levi and closed integral torus,
    with a common field for the diagram and the integral coordinates. -/
structure AdjointModel (N : DiagramPinned F (SeparableClosure F))
    (H : LocalFieldIntegralModel F N.group) where
  P : DiagramPinned F (SeparableClosure F)
  ν : P.datum.Y
  levi : DiagramStandardFace P M ν
  dominant : ∀ i ∈ P.datum.simple, 0 ≤ P.datum.datum.root' i ν
  adj : DiagramAdjointMap P N
  chamber : N.RationalChamber
  integral : LiePinnedModel N H
  stage : integral.SplitStage
  contains : stage.field.toIntermediateField ≤
    (IsScalarTower.toAlgHom F D.L (SeparableClosure F)).fieldRange
  localData : LocalField.TopologicalData F D.L

namespace AdjointModel

variable {D} {N : DiagramPinned F (SeparableClosure F)} {H : LocalFieldIntegralModel F N.group}
  (A : D.AdjointModel N H)

abbrev cover := A.adj.cover A.levi A.chamber
abbrev face : A.cover.Face := A.adj.face A.levi A.chamber A.dominant
abbrev coordinates := A.stage.atStage A.localData A.contains

def character : N.integralPoints H →* ℂˣ := D.multiplier A.cover A.coordinates

end AdjointModel
end PinnedLieTarget

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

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
namespace PinnedAlignment

variable (R : PinnedAlignment S B₀ Δ)

/-- One contributing shifted class, expressed in the coordinates of the
    refinement. Its barred pinning realizes the barred diagram action. -/
structure ShiftedMatch (y : Fin n) where
  shift : ShiftedClass M₀ Y₀
  point : shift.I.point (shift.L.barredPoint shift.u shift.v) = Δ.m.coverPoint
  presentation : shift.Presentation (B₀.R y) (fun z => R.vector (B₀.incl y z))
  identify : shift.h.datum.datum.Aut ≃* Δ.H.datum.Aut
  barred : ∀ σ : Gal(SeparableClosure F/F),
    Δ.J.b (σ.restrictNormal Δ.L) = identify (pinningStar shift.h.pin σ).val

namespace ShiftedMatch

variable {R} {y : Fin n} (B₂ : R.ShiftedMatch y)

include B₂ in
theorem lifts : R.LiftsAt y := fun Y hY => B₂.presentation.lift B₂.shift Y hY

include B₂ in
theorem target : Y₀ ∈ stableToralClass M₀.pin Δ.m.coverPoint :=
  B₂.point ▸ B₂.shift.origin

variable (N : W.Measures X₀ m)

include B₂ in
theorem nonzero (c : X₀.I) : R.factor c ≠ 0 := by
  apply (Δ.m.rationalFactor_ne_zero Δ.c Δ.q Δ.h Δ.J Δ.Z B₂.target (R.point c)).mpr
  rw [M₀.stableToralClass_eq _ B₂.target]
  exact (R.representatives y B₂.lifts).mem c

/-- The factor uses exactly the vector read from the integral. This also
    fixes the scalar uniquely at any one representative. -/
theorem comparison (y' : Fin n) (c : X₀.I) (t : A.faceIndices) :
    R.coefficient N y' c = (R.aligned.κ y' : ℂ) * Δ.orbit.rationalFactor
      ((R.comparison N).read t (((N.family (fun _ => R.factor)).W t).D.point c)) := by
  rw [R.read_point]
  exact R.coefficient_eq N y' c

include B₂ in
theorem unique (y' : Fin n) (c : X₀.I) (z : ℂ)
    (h : R.coefficient N y' c = z * R.factor c) : z = (R.aligned.κ y' : ℂ) :=
  mul_right_cancel₀ (B₂.nonzero c) (h.symm.trans (R.coefficient_eq N y' c))

include B₂ in
theorem normalized_iff (y' : Fin n) (c : X₀.I) :
    R.aligned.κ y' = 1 ↔ R.coefficient N y' c = R.factor c := by
  constructor
  · intro h
    rw [R.coefficient_eq, h, Units.val_one, one_mul]
  · intro h
    exact Units.ext (B₂.unique N y' c 1 (h.trans (one_mul _).symm)).symm

/-- Normalize at the same class of the integral for any twist for which
    the hyperspecial comparison data are given. -/
theorem hyperspecial {R₀ : MatchedRoots F} {E₀ : MatchedPinning R₀}
    (hF : E₀.FrobeniusTest) (y' : Fin n) (h : R.Normalization E₀ y')
    (x : J y') (a : (B₀.R y').orbit x) (t : A.faceIndices) :
    (R.descent N).factor ⟨y',x⟩ * (B₀.ω ((B₀.R y').transporter x a) : ℂ) =
      Δ.orbit.rationalFactor ((R.comparison N).read t
        (((N.family (fun _ => R.factor)).W t).D.point (B₀.index y' ⟨x,a⟩))) := by
  have he := comparison (R := R) N y' (B₀.index y' ⟨x,a⟩) t
  rw [R.scalar_one hF y' h, Units.val_one, one_mul] at he
  unfold coefficient at he
  rw [Equiv.symm_apply_apply] at he
  exact he

variable [IsAffine M₀.group.X.left]
  {N₀ : DiagramPinned F (SeparableClosure F)} [IsAffine N₀.group.X.left]
  {H₀ : LocalFieldIntegralModel F N₀.group} (U₀ : Δ.AdjointModel N₀ H₀)

include B₂ in
theorem permutes (g : N₀.integralPoints H₀) :
    ∃ e : Equiv.Perm X₀.I, ∀ c,
      g.val • U₀.cover.differential (R.point c) ∈
        orbit U₀.cover.rationalImage (U₀.cover.differential (R.point (e c))) ∧
      R.factor (e c) = (U₀.character g : ℂ) * R.factor c ∧
      ∀ y', R.coefficient N y' (e c) = (U₀.character g : ℂ) * R.coefficient N y' c := by
  obtain ⟨e, he⟩ := Δ.permutes U₀.cover U₀.coordinates U₀.face R.point (R.representatives y B₂.lifts) g
  refine ⟨e, fun c => ⟨(he c).1, (he c).2, fun y' => ?_⟩⟩
  have hf : R.factor (e c) = (U₀.character g : ℂ) * R.factor c := (he c).2
  rw [R.coefficient_eq, R.coefficient_eq, hf, mul_left_comm]

variable (hf : HasDiagramFirstRoots Δ.C (Δ.R.point Δ.m.ε) Δ.q.s)
  (hr : ∃ σ ∈ separableInertia F, (pinningStar B₂.shift.h.pin σ).val ≠ 1)

omit [IsAffine M₀.group.X.left] in
include hf hr in
theorem nontrivial : U₀.character ≠ 1 :=
  Δ.nontrivial U₀.cover U₀.coordinates hf
    ((Δ.ramified_iff U₀.localData B₂.shift.h B₂.identify B₂.barred).mpr hr)

include hf hr in
theorem vanishes [∀ y, Fintype (J y)] (hq : Q.Comparison) (hJ : (R.descent N).IntegralExpansion)
    (E : ∀ (g : N₀.integralPoints H₀) t, R.FaceAction U₀.cover g W t)
    (hm : ∀ t, (N.row t).Standard) : (Q.sums q).transferred = 0 :=
  R.vanishes U₀.cover U₀.face U₀.coordinates hf
    ((Δ.ramified_iff U₀.localData B₂.shift.h B₂.identify B₂.barred).mpr hr)
    N hq hJ y B₂.lifts (R.preservesTerms_of_standard U₀.cover N E hm)

end ShiftedMatch
end PinnedAlignment
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
