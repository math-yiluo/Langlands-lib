import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadTransport
import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent

/-! # Transport of arbitrary-depth Moy–Prasad groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : BuildingData F G) (C : BuildingData F H)
  (e : B.S ≅ C.S) (g : G ≅ H)
  (hg : B.i ≫ g.hom = CommGroupScheme.groupHom e.hom ≫ C.i)

include hg in
/-- Transport the root filtration at any ordinary, strict, or infinite depth. -/
theorem map_depthFiltration_comparison (x : B.Apartment) (b : characterLattice B.S)
    (d : DepthIndex) :
    (B.apartment.depthFiltration x b d).map (rationalPoints.map g.hom) =
      C.apartment.depthFiltration (B.apartmentComparison C e g hg x)
        (characterLattice.congr e b) d := by
  induction d using DepthIndex.ind with
  | ord r =>
    simp only [KPApartmentData.depthFiltration_ord]
    exact B.map_filtration_comparison C e g hg x b r
  | strict r =>
    simp only [KPApartmentData.depthFiltration_strict, KPApartmentData.filtrationPlus,
      Subgroup.map_iSup, B.map_filtration_comparison C e g hg x b]
  | top => simp only [KPApartmentData.depthFiltration_top, Subgroup.map_bot]

variable (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)

private theorem depthTorusFiltration_ord_toNNReal (d : ℝ) :
    B.depthTorusFiltration hT (DepthIndex.ord d) =
      B.minimalCongruentTorusFiltration hT d.toNNReal := by
  rw [depthTorusFiltration, dite_eq_right (DepthIndex.ord_ne_top d)]
  rfl

include hg in
/-- The centralizer isomorphism transports the torus filtration at any depth. -/
theorem map_depthTorusFiltration_comparison (d : DepthIndex) :
    (B.depthTorusFiltration hT d).map
        (rationalPoints.map (centralizerComparisonIso B C e g hg).hom) =
      C.depthTorusFiltration hU d := by
  induction d using DepthIndex.ind with
  | ord r =>
    simp only [depthTorusFiltration_ord_toNNReal]
    exact B.map_minimalCongruentTorusFiltration_comparison C e g hg hT hU r.toNNReal
  | strict r =>
    simp only [depthTorusFiltration_strict, Subgroup.map_iSup,
      B.map_minimalCongruentTorusFiltration_comparison C e g hg hT hU]
  | top => simp only [depthTorusFiltration_top, Subgroup.map_bot]

include e hg in
/-- The torus filtration images commute with the ambient isomorphism. -/
theorem map_depthTorusImage_comparison (d : DepthIndex) :
    ((B.depthTorusFiltration hT d).map (rationalPoints.map B.centralizer.j)).map
        (rationalPoints.map g.hom) =
      (C.depthTorusFiltration hU d).map (rationalPoints.map C.centralizer.j) := by
  rw [← B.map_depthTorusFiltration_comparison C e g hg hT hU d,
    Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext z
  simp only [MonoidHom.coe_comp, Function.comp_apply,
    ← rationalPoints.map_comp_apply, centralizerComparisonIso_hom_comp]

set_option maxHeartbeats 800000 in
include hg in
/-- Based isomorphisms transport arbitrary-depth generated subgroups, with
the same torus depth and matching depths on the corresponding roots. -/
theorem map_depthMoyPrasad_comparison (x : B.Apartment)
    (f : characterLattice B.S → DepthIndex) (f' : characterLattice C.S → DepthIndex)
    (hzero : f' 0 = f 0)
    (hdepth : ∀ b ∈ relativeRoots B.i, f' (characterLattice.congr e b) = f b) :
    (B.depthMoyPrasad hT x f).map (rationalPoints.map g.hom) =
      C.depthMoyPrasad hU (B.apartmentComparison C e g hg x) f' := by
  unfold depthMoyPrasad
  rw [Subgroup.map_sup, map_depthTorusImage_comparison B C e g hg hT hU, hzero,
    Subgroup.map_iSup]
  apply congrArg ((C.depthTorusFiltration hU (f 0)).map
    (rationalPoints.map C.centralizer.j) ⊔ ·)
  apply le_antisymm
  · refine iSup_le fun b => ?_
    rw [B.map_depthFiltration_comparison C e g hg x b, ← hdepth b b.property]
    exact le_iSup (fun b' : relativeRoots C.i => C.apartment.depthFiltration
      (B.apartmentComparison C e g hg x) b' (f' b')) (relativeRootsTransportEquiv e g hg b)
  · refine iSup_le fun b' => ?_
    obtain ⟨b, rfl⟩ := (relativeRootsTransportEquiv e g hg).surjective b'
    apply le_iSup_of_le b
    change C.apartment.depthFiltration (B.apartmentComparison C e g hg x)
        (characterLattice.congr e b) (f' (characterLattice.congr e b)) ≤ _
    rw [hdepth b b.property, B.map_depthFiltration_comparison C e g hg x b]

/-- The arbitrary-depth transport assertion for two supplied building data and
an isomorphism carrying one specified maximal split torus onto the other. -/
def DepthMoyPrasadIsoTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (B : BuildingData F G) (C : BuildingData F H)
    (e : B.S ≅ C.S) (g : G ≅ H)
    (hg : B.i ≫ g.hom = CommGroupScheme.groupHom e.hom ≫ C.i)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)
    (x : B.Apartment) (f : characterLattice B.S → DepthIndex)
    (f' : characterLattice C.S → DepthIndex),
    f' 0 = f 0 →
    (∀ b ∈ relativeRoots B.i, f' (characterLattice.congr e b) = f b) →
    (B.depthMoyPrasad hT x f).map (rationalPoints.map g.hom) =
      C.depthMoyPrasad hU (B.apartmentComparison C e g hg x) f'

theorem depthMoyPrasadIsoTransport : DepthMoyPrasadIsoTransportStatement.{u} := by
  intro F _ _ _ _ G H _ _ B C e g hg hT hU x f f' hzero hdepth
  exact B.map_depthMoyPrasad_comparison C e g hg hT hU x f f' hzero hdepth

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
