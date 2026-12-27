import Langlands.Endoscopy.Weighted.DiagramGeometricFaceChart
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Realizing the ambient lattice map through the Lie centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LieTorusTwist LocalDuality DiagramParameter
open GroupScheme.TorusPointsTensorGalois CharZeroLocalField ShiftedClass LocalGalois
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace ShiftedClass.TorusPlacement

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : LieOrbitFactor (Points K p.group) (extend K p.group X) (Points K T.toGrp)}
  (P : B.TorusPlacement i) (A : UpperTorus T d)

/-- Identify the composite through the Lie centralizer by testing it in
    the ambient group after base change. -/
theorem differential_into_eq (v : baseChanged F K T ⟶ baseChanged F K P.T)
    (hv : CommGroupScheme.groupHom v ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map P.t =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (A.u ≫ B.D.f ≫ i)) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (P.differential A ≫ (Additive.ofMul P.intoTorus : P.S ⟶ P.T)) = v := by
  let b := algebraBaseMap F K
  let H := GroupScheme.baseChange b
  have : Mono (H.map P.t).hom.hom := (P.maximal.2.1.baseChange b).mono_overHom
  have he : (CommGroupScheme.groupHom (P.differential A) ≫ P.intoTorus) ≫ P.t =
      A.u ≫ B.D.f ≫ i := by
    rw [Category.assoc, P.intoTorus_comp, ← Category.assoc, P.differential_comp, Category.assoc]
  have h : H.map (CommGroupScheme.groupHom (P.differential A) ≫ P.intoTorus) ≫ H.map P.t =
      CommGroupScheme.groupHom v ≫ H.map P.t := by
    rw [← Functor.map_comp, he]
    exact hv.symm
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply (cancel_mono (H.map P.t).hom.hom).mp
  exact congrArg (fun f => f.hom.hom) h

end ShiftedClass.TorusPlacement

namespace DiagramForwardEllipticFace.GeometricChart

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
  {E : DiagramForwardEllipticFace I r}
  {R : DiagramRootChart E.small.lattice (SeparableClosure F) S} {x : r.lie}
  (Q : E.GeometricChart R x T₀ W)

private def mapLattice : r.datum.Y →ₗ[ℤ] GeometricIntegralForms.Lattice F (SeparableClosure F) W :=
  (Q.V.ident.toAddMonoidHom.comp E.small.maps.f).toIntLinearMap

/-- The fixed torus map in the pinned coordinates, realized over the
    geometric field from the integral diagram map. -/
def fixedMap : r.pin.toSplitPinning.torus ⟶ baseChanged F (SeparableClosure F) W :=
  (IsSplitTorus.exists_hom_of_cocharacterMap (A := r.pin.toSplitPinning.torus)
    (C := baseChanged F (SeparableClosure F) W) r.pin.isSplitTorus Q.mapLattice).choose

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom S.toGrp.X.hom] in
theorem fixedMap_apply (y : r.datum.Y) : y ≫ Q.fixedMap = Q.V.ident (E.small.maps.f y) :=
  (IsSplitTorus.exists_hom_of_cocharacterMap (A := r.pin.toSplitPinning.torus)
    (C := baseChanged F (SeparableClosure F) W) r.pin.isSplitTorus Q.mapLattice).choose_spec y

/-- The geometric map from the actual stabilizer torus to the diagram's
    ambient torus. -/
def ambientMap : baseChanged F (SeparableClosure F) T₀ ⟶ baseChanged F (SeparableClosure F) W :=
  Q.realization.c.hom ≫ Q.fixedMap

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsAffineHom S.toGrp.X.hom] in
theorem ambientMap_apply (y : r.datum.Y) :
    Q.coord.ident y ≫ Q.ambientMap = Q.V.ident (E.small.maps.f y) := by
  rw [ambientMap, ← Category.assoc, Q.realization.ident, Q.fixedMap_apply]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  {t : DiagramTorusMatch (R.descend h₀)} {D : DiagramShiftData E.small n} {Y : m.lie}
  (A : t.FiniteShift D Y) (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T₀).toGrp)
  (hp : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj r.pin.torus).toGrp)
  (hW : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj W).toGrp)
  (hc : Continuous (algebraMap F L)) (hL : ∀ z : L, ‖z‖ = spectralNorm F L z)
  (ho : 2 < residueChar F)
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : n.group ⟶ G}
  (P : (A.shifted hx).TorusPlacement i)
  (e : baseChanged F (SeparableClosure F) W ≅ baseChanged F (SeparableClosure F) P.T)

/-- The geometric inclusion, before any comparison of cohomological factors. -/
def RealizesInclusion : Prop :=
  CommGroupScheme.groupHom (Q.ambientMap ≫ e.hom) ≫
    (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map P.t =
  (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
    (Q.realization.j ≫ D.f ≫ i)

/-- The character comparison uses the same torus and conjugating element
    as the pinned Lie splitting, and the actual lower and ambient inclusions. -/
def ambientCoordinates (he : Q.RealizesInclusion A hx P e) :
    (Q.chart A hx hS hT hp hW hc hL ho).AmbientCoordinates P where
  A := ⟨Q.torus, Q.realization.j, fun v => (Q.realization.point v).symm⟩
  l := by
    let l := Q.V.ident.trans (cocharacterLattice.congr e)
    exact l
  lift y := by
    let U : UpperTorus T₀ (Q.chart A hx hS hT hp hW hc hL ho).target.orbit :=
      ⟨Q.torus, Q.realization.j, fun v => (Q.realization.point v).symm⟩
    change extendIdentification T₀ (Q.coord.coordinates hT hp).split
      (Q.coord.coordinates hT hp).ident (SeparableClosure F) y ≫
      (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
        (P.differential U ≫ (Additive.ofMul P.intoTorus : P.S ⟶ P.T)) =
        cocharacterLattice.congr e (Q.V.ident (E.small.maps.f y))
    rw [Q.coord.extend_coordinates, P.differential_into_eq U (Q.ambientMap ≫ e.hom) he,
      ← Category.assoc, Q.ambientMap_apply, cocharacterLattice.congr_apply]

end DiagramForwardEllipticFace.GeometricChart
end Langlands.Endoscopy.Weighted
