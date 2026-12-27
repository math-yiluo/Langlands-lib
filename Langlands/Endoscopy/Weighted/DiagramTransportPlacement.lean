import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof
import Langlands.Endoscopy.Weighted.DiagramLowerPlacement
import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplitting
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Torus.SplittingDescentHelpers

/-! # Ambient coordinates of a transported lower torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramForwardEllipticFace.GeometricChart
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie RationalLie
open Nonstandard CentralProjection StableOrbit LocalDuality DiagramParameter
open CharZeroLocalField ShiftedClass LocalGalois GroupScheme.TorusPointsTensorGalois
open GaloisPointComparison (baseChangeCoeffEquiv)
open DiagramReferenceCoordinates DiagramUnramifiedCharts
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {H : DiagramReference F}
  {Z : DiagramCentralCocycle H} {δ : Type v}
  {B : TwistedSpace (H.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) δ}
  {O : DiagramOrigin Z B} {ε : H.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {J : DiagramUnramified O ε}
  {m a h b g p r n : DiagramPinned F (SeparableClosure F)}
  {X : DiagramLieData m a h b g} {I : DiagramInnerData X p}
  {S T₀ W : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom S.toGrp.X.hom]
  {E : DiagramForwardEllipticFace I r}
  {R : DiagramRootChart E.small.lattice (SeparableClosure F) S} {x : r.lie}
  (Q : E.GeometricChart R x T₀ W)
  {C : DiagramReferenceCoordinates H X.D m.datum} (U : DiagramUnramifiedCharts J X C)
  {D : DiagramShiftData E.small n} {i : n.group ⟶ H.G}
  {N₀ : Subgroup (H.G.affinePoints (CommAlgCat.of F (SeparableClosure F)))}
  {z : H.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
attribute [local instance] affineGroup affineSource affineFixed

omit [IsAffineHom S.toGrp.X.hom] in
private theorem ambient_chart (hw : IsSplitTorus (baseChanged F Ω W).toGrp) :
    ∃ e : baseChanged F Ω W ≅ baseChanged F Ω J.pair.S, ∀ y : g.datum.Y,
      CommGroupScheme.groupHom (Q.V.ident (X.C.g y)) ≫ CommGroupScheme.groupHom e.hom ≫
        (bc).map J.pair.s = CommGroupScheme.groupHom y ≫ U.target ≫ (bc).map J.point.twist.i := by
  let d := Q.V.ident.symm.trans
    (C.source.toAddEquiv.trans (cocharacterLattice.congr J.pair.c).symm)
  obtain ⟨e, he⟩ := DiagramUnramifiedSplittingProof.exists_iso_of_cocharacterEquiv hw
    (GaloisPinningData.isSplitTorus_separableClosure J.pair.S J.pair.maxS.1) d.toIntLinearEquiv
  refine ⟨e, fun y => ?_⟩
  have hf := U.second_eq y
  have hs : C.source (X.C.g y) = diagramPush ((bc).map J.torus.w ≫
      CommGroupScheme.groupHom J.pair.c.hom) (y ≫ U.second.hom) := by
    rw [← hf]
    exact C.source.apply_symm_apply _
  have h : Q.V.ident (X.C.g y) ≫ e.hom = (y ≫ U.second.hom) ≫
      (Additive.ofMul ((bc).map J.torus.w) : baseChanged F Ω J.torus.W ⟶
        baseChanged F Ω J.pair.S) := by
    rw [he]
    change (cocharacterLattice.congr J.pair.c).symm
      (C.source (Q.V.ident.symm (Q.V.ident (X.C.g y)))) = _
    rw [AddEquiv.symm_apply_apply, hs]
    apply (cocharacterLattice.congr J.pair.c).injective
    rw [AddEquiv.apply_symm_apply, cocharacterLattice.congr_apply, Category.assoc]
    rfl
  rw [← Category.assoc]
  change CommGroupScheme.groupHom (Q.V.ident (X.C.g y) ≫ e.hom) ≫ _ = _
  rw [h]
  change ((CommGroupScheme.groupHom y ≫ CommGroupScheme.groupHom U.second.hom) ≫
    (bc).map J.torus.w) ≫ _ = _
  unfold DiagramUnramifiedCharts.target
  rw [Category.assoc, ← Functor.map_comp, ← J.torus.square, Functor.map_comp,
    Category.assoc, Category.assoc]
  rfl

variable (ht : IsDiagramTorusTransport g n (U.target ≫
  (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map J.point.twist.i)
  i D.inner N₀ z)

omit [IsAffineHom S.toGrp.X.hom] in
include ht in
/-- Transport in the actual unramified diagram supplies both maximality
    and the lower cocharacter equations for the ambient torus. -/
theorem exists_reading (hw : IsSplitTorus (baseChanged F Ω W).toGrp) :
    ∃ jW : (baseChanged F Ω W).toGrp ⟶ (bc).obj H.G,
      IsMaximalTorus jW ∧ Q.ReadsLower jW D i := by
  obtain ⟨e, he⟩ := Q.ambient_chart U hw
  obtain ⟨d, hd, u, -, hu⟩ := ht
  let ρ := ((bc).obj H.G).innerIso ((baseChangeCoeffEquiv F Ω H.G).symm (z * u))
  let e' : (baseChanged F Ω W).toGrp ≅ (baseChanged F Ω J.pair.S).toGrp :=
    ⟨CommGroupScheme.groupHom e.hom, CommGroupScheme.groupHom e.inv,
      congrArg CommGroupScheme.groupHom e.hom_inv_id, congrArg CommGroupScheme.groupHom e.inv_hom_id⟩
  let j := CommGroupScheme.groupHom e.hom ≫ (bc).map J.pair.s
  have : Smooth H.G.X.hom := H.redG.smooth
  have hj : IsMaximalTorus j := IsMaximalTorus.iso_comp (T' := baseChanged F Ω W)
    (T := baseChanged F Ω J.pair.S) e'
    ((maximalTorusBaseChange F Ω H.G _ _ J.pair.maxS.1 J.pair.maxS.2.1).mp J.pair.maxS)
  refine ⟨(j ≫ ρ.hom) ≫ (Q.rotation D i).inv,
    (hj.comp_iso ρ).comp_iso (Q.rotation D i).symm, fun y => ?_⟩
  rw [Category.assoc (j ≫ _), Iso.inv_hom_id, Category.comp_id, ← Category.assoc]
  have h₁ : CommGroupScheme.groupHom (Q.V.ident (X.C.g y)) ≫ j = _ := he y
  rw [h₁, Category.assoc, ← hu, ← Category.assoc]
  change CommGroupScheme.groupHom (y ≫ d.hom) ≫ _ = _
  rw [hd]
  rfl

variable {L N : Type}
  [NormedField L] [Algebra F L] [CharZero L] [IsUltrametricDist L]
  [CompleteSpace L] [FiniteDimensional F L] [IsGalois F L]
  [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
  [NormedField N] [Algebra F N] [CharZero N] [IsUltrametricDist N]
  [CompleteSpace N] [FiniteDimensional F N] [IsGalois F N]
  [Algebra N (SeparableClosure F)] [IsScalarTower F N (SeparableClosure F)]
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj S).toGrp}
  {t : DiagramTorusMatch (R.descend h₀)} {Y : m.lie}
  (A : t.FiniteShift D Y) (hx : x ∈ stableToralClass r.pin (E.small.point t.geometricBarred))
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj S).toGrp)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T₀).toGrp)
  (hp : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj r.pin.torus).toGrp)
  (hW : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj W).toGrp)
  (hc : Continuous (algebraMap F L)) (hL : ∀ z : L, ‖z‖ = spectralNorm F L z)
  (ho : 2 < residueChar F)
  (P : (A.shifted hx).TorusPlacement i)

/-- The geometric coordinates for the actual placement with any common
    finite splitting field, using the given diagram transporter. -/
def transportedCoordinates (tr : IsDiagramTorusTransport g n
    (U.target ≫ (bc).map J.point.twist.i) i D.inner N₀ z) :
    (Q.chart A hx hS hT hp hW hc hL ho).AmbientCoordinates P := by
  have hw := IsSplitTorus.baseChange_fieldTower F L Ω W.toGrp hW
  let jW := (Q.exists_reading U tr hw).choose
  have hj := (Q.exists_reading U tr hw).choose_spec
  exact Q.ambientCoordinates A hx hS hT hp hW hc hL ho P
    (Q.placedIso jW hj.2 A hx P hj.1) (Q.placedIso_spec jW hj.2 A hx P hj.1)

end Langlands.Endoscopy.Weighted.DiagramForwardEllipticFace.GeometricChart
