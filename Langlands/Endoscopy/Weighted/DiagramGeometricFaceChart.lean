import Langlands.Endoscopy.Weighted.DiagramFaceChart
import Langlands.Endoscopy.Weighted.DiagramGeometricMatch
import Langlands.Endoscopy.Weighted.DiagramMatchingDescent
import Langlands.Endoscopy.Weighted.LieConjugatedCoordinates
import Langlands.Endoscopy.Weighted.ShiftedMatchedPinning
import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedSignedRoots

/-! # A common splitting field for a fixed shifted class on the elliptic face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LieTorusTwist LocalDuality DiagramParameter
open CharZeroLocalField LocalGalois LocalGalois.Separable GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {F L N : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [NormedField L] [Algebra F L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] [FiniteDimensional F L] [IsGalois F L]
  [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
  [NormedField N] [Algebra F N] [CharZero N] [IsUltrametricDist N]
  [CompleteSpace N] [FiniteDimensional F N] [IsGalois F N]
  [Algebra N (SeparableClosure F)] [IsScalarTower F N (SeparableClosure F)]
  {m a h b g p r n : DiagramPinned F (SeparableClosure F)}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X p}
  {S T₀ W : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]

namespace DiagramTorusMatch

variable {R : DiagramRootChart I.lattice (SeparableClosure F) S}
  {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  (t : DiagramTorusMatch (R.descend h₀))
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (hc : Continuous (algebraMap F L))

/-- Read the signed tests in the geometric chart and solve again over the
chosen field, keeping all three rational inputs. -/
def atField : DiagramTorusMatch (R.descend hS) :=
  let M : DiagramGeometricMatch R :=
    ⟨t.bound, t.ε, t.X, t.g, t.nilpotent, t.exponential,
      (R.descend_roots h₀ _).mp t.roots, (R.descend_regular h₀ _).mp t.regular⟩
  (M.descend hS hc).toMatch X.first X.second

omit [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L]
  [CharZero N] [IsUltrametricDist N] [CompleteSpace N] [FiniteDimensional F N] in
theorem atField_parameters :
    ((t.atField hS hc).barDerived, (t.atField hS hc).barCenter, (t.atField hS hc).ambientCenter) =
      (t.barDerived, t.barCenter, t.ambientCenter) :=
  (t.atField hS hc).geometric_second_eq t rfl

end DiagramTorusMatch

namespace DiagramForwardEllipticFace

variable {E : DiagramForwardEllipticFace I r}
  {R : DiagramRootChart E.small.lattice (SeparableClosure F) S} {x : r.lie}

/-- Geometric torus data for the fixed rational origin, independent of
which common finite extension is used to compute the two factors. -/
structure GeometricChart (E : DiagramForwardEllipticFace I r)
    (R : DiagramRootChart E.small.lattice (SeparableClosure F) S) (x : r.lie)
    (T₀ W : CommGroupScheme (Spec (CommRingCat.of F))) where
  full : Function.Surjective I.ambient
  fold : DiagramFolding E.small.lattice
  torus : IsTorus T₀.toGrp
  coord : LieGeometricCoordinates r T₀
  splitting : LieSplitting (Points (SeparableClosure F) r.group) (extend (SeparableClosure F) r.group x)
    (affinePoints T₀.toGrp (CommAlgCat.of F (SeparableClosure F)))
  realization : coord.Conjugated splitting
  f : T₀ ⟶ S
  pairing : ∀ χ y, latticePairing _ (R.coord χ)
    (coord.ident y ≫ (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map f) =
    m.datum.datum.toLinearMap χ (X.T.π (E.small.maps.f y))
  V : E.small.diagram.AbsoluteTransport R W
  based : X.T.θ.indexEquiv '' X.D.simple = X.D.simple
  s : X.D.Y →+ Additive ℂˣ
  parameter : ∀ σ i, i ∈ X.D.simple → s (orbitSum (D := X.D) X.T.θ i) =
    s ((V.ambient σ).coweightEquiv.symm (orbitSum (D := X.D) X.T.θ i))

namespace GeometricChart

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable (Q : E.GeometricChart R x T₀ W)
  {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  {t : DiagramTorusMatch (R.descend h₀)} {D : DiagramShiftData E.small n} {Y : m.lie}
  (A : t.FiniteShift D Y) (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T₀).toGrp)
  (hp : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj r.pin.torus).toGrp)
  (hW : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj W).toGrp)
  (hc : Continuous (algebraMap F L)) (hL : ∀ z : L, ‖z‖ = spectralNorm F L z)
  (ho : 2 < residueChar F)

/-- A signed pinned chart on the original class, even when its finite
shift was constructed over a different field. -/
def chart : (A.shifted hx).PinnedChart T₀ where
  L := L
  S := S
  R := R.descend hS
  m := t.atField hS hc
  q := (R.descend hS).transferRoots (t.atField hS hc).regular hL ho Q.s t.ε
  fold := Q.fold
  coroot := E.small_coroot Q.full
  centralizer := E.small_centralizer Q.full (Q.coord.pin hT hp)
    (R.matching hS Q.coord hT hp Q.f Q.pairing)
  U := Q.coord.twist hT hp
  Z := Q.realization.splitting hT hp E.face.chamber Q.torus
  V := Q.V.pinned hS hW
  based := Q.based
  parameter := Q.V.parameter hS hW Q.s Q.parameter
  matching := R.matching hS Q.coord hT hp Q.f Q.pairing
  derived := congrArg Prod.fst (t.atField_parameters hS hc)
  center := congrArg (fun u => u.2.1) (t.atField_parameters hS hc)

variable {k : ℕ} (hk : ¬residueChar F ∣ k) (hε : t.ε ^ k = 1)

/-- The matched pinning can use the signed characters of this chart directly. -/
def rootConditions : (Q.chart A hx hS hT hp hW hc hL ho).RootConditions where
  odd := ho
  n := k
  order := hk
  torsion := hε
  asymmetric := ((Q.chart A hx hS hT hp hW hc hL ho).target.signed hL ho).asymmetric
  tame := ((Q.chart A hx hS hT hp hW hc hL ho).target.signed hL ho).tame

include hk hε in
theorem normalization (hperiod : ¬residueChar F ∣ X.T.n)
    (hs : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp)) :
    let C := Q.chart A hx hS hT hp hW hc hL ho
    C.q.UnitData ∧ C.q.leading C.m.ε = 1 ∧ typeThreeCorrection C.q.factor = 1 := by
  let u := t.atField hS hc
  let q := (R.descend hS).transferRoots u.regular hL ho Q.s u.ε
  have hu : q.UnitData :=
    (R.descend hS).unitData_of_unramified u.regular hL ho Q.s u.ε hperiod hs u.split
  exact ⟨hu, q.normalization u.ε u.hexp u.continuous u.split u.bound ho hk hε hperiod
    hu.character hu.group hu.lie⟩

end GeometricChart
end DiagramForwardEllipticFace
end Langlands.Endoscopy.Weighted
