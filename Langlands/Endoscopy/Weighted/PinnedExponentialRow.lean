import Langlands.Endoscopy.Weighted.PinnedShiftedLevi
import Langlands.Endoscopy.Weighted.ShiftedCoverRegular
import Langlands.Endoscopy.Weighted.ShiftedJordanPoint
import Langlands.Endoscopy.Weighted.ShiftedExponentialRow

/-! # The shifted covering Levi of an exponential row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w' a b d s
attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality

/-- The geometric position of a shifted exponential row in the original
Levi and the covering Levi. Regularity is tested downstairs. -/
structure ExponentialPosition where
  P : CentralizerPoint T ((I.originChart K).i.comp E.ambient.toMonoidHom) ((I.originChart K).x ∘ E.space)
  C : CentralizerModel P
  L : CentralizerLevi C
  Cv : CentralizerCover L
  torus : Cv.TorusModel
  M : DiagramPinned F (SeparableClosure F)
  N : DiagramPinned F (SeparableClosure F)
  [affM : IsAffine M.group.X.left]
  [affN : IsAffine N.group.X.left]
  Y : Space M.group
  shift : ShiftedClass M Y
  V₁ : LiePinnedCover M N
  H₁ : LocalFieldIntegralModel F N.group
  action : PinnedCoverAction torus V₁ H₁
  low : shift.n.group ≅ L.R
  square : action.e.hom ≫ Cv.πR = shift.D.f ≫ low.hom
  row : shift.ExponentialRow S y (low.hom ≫ L.rM)
  group : row.equiv = I.group.toMulEquiv
  origin : Q.L.incl row.η₀ = E.space P.point
  range : row.incl.range ≤ S.N y ∧
    S.N y ≤ (E.ambient.toMonoidHom.comp (rationalPoints.map P.incl)).range
  central : ∀ z : Space P.D, ⁅L.exponentialVector low.hom shift.Z, z⁆ = 0
  regular : ∀ x, RegularTorus (L.exponentialVector low.hom (row.x x))

namespace ExponentialPosition
attribute [instance] affM affN
variable {I K S y} (A : ExponentialPosition I K S y)

theorem incl (g : rationalPoints A.shift.n.group) :
    E.ambient (rationalPoints.map A.P.incl (rationalPoints.map (A.L.l ≫ A.L.p)
      (rationalPoints.map A.low.hom g))) = A.row.incl g := by
  rw [A.L.map_incl_map, rationalPoints_map_map A.low.hom A.L.rM]
  change _ = (A.row.equiv (rationalPoints.map (A.low.hom ≫ A.L.rM) g)).val
  rw [A.group]
  rfl

theorem factor (x : J) :
    E.space.symm (S.ϕ ⟨y,x⟩) = B.left (rationalPoints.map m (A.row.u x)) A.P.point := by
  apply E.space.injective
  rw [Equiv.apply_symm_apply, ← A.row.lift, I.incl, A.origin, A.group, E.left]
  rfl

/-- Differentiation of the covering square and inversion of the shift
on its stable locus supply the central difference for every translate. -/
def projection : CentralizerCover.ShiftedProjection A.row.refinement A.Cv where
  lower := rationalPoints.mapEquiv A.low
  embed := (Lie.targetEquiv A.low F).toEmbedding
  read := A.action.embed
  equivariant g v := (LeviDescentActual.smul_targetMapLieHom A.low.hom g v).symm
  Z := Lie.targetMapLinear A.low.hom F A.shift.Z
  central := A.central
  lift v hv := by
    let X₁ := A.row.projection.pr v
    have he := congrArg (fun f => Lie.targetMapLinear f F X₁) A.square
    simp only [Lie.targetMapLinear_comp, LinearMap.comp_apply] at he
    change Lie.targetMapLinear A.Cv.πR F (Lie.targetMapLinear A.action.e.hom F X₁) +
      Lie.targetMapLinear A.low.hom F A.shift.Z = Lie.targetMapLinear A.low.hom F v
    rw [he, ← map_add]
    exact congrArg (Lie.targetMapLinear A.low.hom F) (A.row.projection.right v hv)
  regular := A.regular

/-- Use the actual refinement and coordinates of the exponential row,
including its orbit transporters and chosen representatives. -/
def shifted [Finite J] : ShiftedLevi I K S y where
  P := A.P
  C := A.C
  L := A.L
  Cv := A.Cv
  torus := A.torus
  M := A.M
  N := A.N
  Y := A.Y
  shift := A.shift
  V₁ := A.V₁
  H₁ := A.H₁
  action := A.action
  low := A.low
  square := A.square
  R := A.row.refinement
  levi := A.row.levi
  lower := MulEquiv.refl _
  upper := MulEquiv.refl _
  map _ := rfl
  coord := Function.Embedding.refl _
  read := Function.Embedding.refl _
  equivariant _ _ := rfl
  equivariantSC := A.row.projection.restrict
  presentation := A.row.presentation
  projection := A.row.projection.right
  central := A.central
  incl := A.incl
  range := A.range
  regular := A.regular
  cover_regular := A.projection.refined_regular A.torus
  unip x := rationalPoints.map m (A.row.u x)
  jordan x := A.L.jordan_of_pair A.low.hom (Y := A.row.x x) (u := A.row.u x)
    (A.row.image x) (A.factor x)
  log x := A.L.log_of_pair A.low.hom (Y := A.row.x x) (u := A.row.u x) (A.row.image x)

end ExponentialPosition
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
