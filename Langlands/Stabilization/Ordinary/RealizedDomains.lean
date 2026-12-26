import Langlands.Stabilization.Ordinary.RealizedLevelTarget
import Langlands.Stabilization.Ordinary.Spectral.DiscreteDomain

/-! # The geometric and projected height domains of a realized tensor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary CentralFibre Langlands.Stabilization.Geometric
open Langlands.Stabilization.Ordinary.Spectral Langlands.Stabilization.Ordinary.RealizedTests

namespace Langlands.Stabilization.Ordinary.RealizedLevels

universe w
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {Z : GlobalCentralTorus G} {ζ : Z.Character} {i : G.Index}
  {A : CentralDatum F (G.component i).G} {V : Finset (Place F)}

/-- Localization followed by passage to the coefficient model recovers
the actual adelic coordinate. -/
theorem toPlacePoints_atPlace {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D)
    (x : AdelicGroupPoints F C.G) :
    l.toPlacePoints (l.atPlace x) = AdelicGroupPoints.atPlace F C.G v x := by
  let y := (GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).symm
    (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.projection F v)) x)
  have hinv : rationalPoints.map l.iso.inv (l.atPlace x) = y := by
    change ((y ≫ l.iso.hom.hom.hom) ≫ l.iso.inv.hom.hom) = y
    simp only [Category.assoc, ← Grp.comp_hom_hom, l.iso.hom_inv_id, Grp.id_hom_hom,
      Category.comp_id]
  simp only [ComponentLocalization.toPlacePoints, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, hinv, y, MulEquiv.apply_symm_apply]
  rw [← MonoidHom.comp_apply, ← C.G.affinePointMap_comp]
  cases v <;> rfl

theorem toPlacePoints_injective {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    Function.Injective l.toPlacePoints := by
  let e := CommAlgCat.isoMk (AtPlace.equiv F v)
  have hi : Function.Injective (C.G.affinePointMap e.hom) := by
    intro x y h
    have h' := congrArg (C.G.affinePointMap e.inv) h
    rwa [← MonoidHom.comp_apply, ← C.G.affinePointMap_comp, ← MonoidHom.comp_apply,
      ← C.G.affinePointMap_comp, e.hom_inv_id, C.G.affinePointMap_id] at h'
  exact hi.comp ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).injective.comp
    (rationalPoints.mapEquiv l.iso.symm).injective)

/-- All the local coordinates on the component, in the two point models. -/
def pointsEquiv (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index) :
    G.ComponentPoints V (G.indices V i) ≃* PlacesPoints F (G.component i).G V where
  toFun := DiscreteDomain.points G V i
  invFun y := localPoints i V (ofPlaces F (G.component i).G V y)
  left_inv x := by
    funext v
    apply toPlacePoints_injective ((G.localization v.val).component i)
    exact (toPlacePoints_atPlace _ _).trans (atPlace_ofPlaces F _ V v _)
  right_inv y := by
    funext v
    exact (toPlacePoints_atPlace _ _).trans (atPlace_ofPlaces F _ V v y)
  map_mul' x y := funext fun v => map_mul ((G.localization v.val).component i).toPlacePoints _ _

theorem height_pointsEquiv (x : G.ComponentPoints V (G.indices V i)) :
    placesHeight F (G.component i).G V (pointsEquiv G V i x) = G.height V i x :=
  DiscreteDomain.height_points G V i x

theorem Matches.mem_domain (hA : Matches Z ζ i A) (x : AdelicGroupPoints F (G.component i).G) :
    x ∈ domain A.Z ↔ x ∈ Z.adelicDomain i := by
  rw [hA.image]
  exact mem_domain_map Z.induced.isTorus.isConnectedReductive_of_fieldSplitting (Z.embed i) x

theorem Matches.mem_localDomain (hA : Matches Z ζ i A) (harch : ∀ w, Sum.inl w ∈ V)
    (x : G.ComponentPoints V (G.indices V i)) :
    pointsEquiv G V i x ∈ localDomain V A.Z ↔ x ∈ Z.domain V (G.indices V i) := by
  rw [domain_indices Z harch]
  change _ ↔ (G.height V i x).toAdd ∈ LinearMap.range
    (realCharacterDualMap F Z.Z.toGrp (G.component i).G (Z.embed i))
  rw [← height_pointsEquiv]
  exact hA.mem_domain (ofPlaces F (G.component i).G V (pointsEquiv G V i x))

/-- Componentwise identification of the geometric height domain with the
local domain of the matching central datum. -/
def domainEquiv (hA : Matches Z ζ i A) (harch : ∀ w, Sum.inl w ∈ V) :
    Z.domain V (G.indices V i) ≃* localDomain V A.Z where
  toFun x := ⟨pointsEquiv G V i x.val, (hA.mem_localDomain harch x.val).mpr x.property⟩
  invFun y := ⟨(pointsEquiv G V i).symm y.val, (hA.mem_localDomain harch _).mp (by
    rw [MulEquiv.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext ((pointsEquiv G V i).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((pointsEquiv G V i).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul (pointsEquiv G V i) x.val y.val)

theorem level_domainEquiv (Lv : TransferLevels G) (hA : Matches Z ζ i A)
    (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V)
    (x : Z.domain L.V (G.indices L.V i)) :
    level (coordinates Lv ζ) i L f (domainEquiv hA harch x) =
      (LocalLabels.ofLevels Lv ζ).geometric harch Z f ⟨G.indices L.V i, x⟩ := by
  rw [level_eq_pointEval i Lv ζ L harch]
  exact congrArg (fun y => (LocalLabels.ofLevels Lv ζ).pointEval harch (G.indices L.V i) y f)
    ((pointsEquiv G L.V i).symm_apply_apply x.val)

/-- Agreement for the map to the projected tests of one component. -/
theorem realize_domainEquiv {Lv : TransferLevels G} (hF : FitsStatement F G Z ζ Lv)
    (hA : Matches Z ζ i A) (hK : ArchFits (coordinates Lv ζ) i A)
    (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (f : (Lv.tests ζ).At L.V)
    (x : Z.domain L.V (G.indices L.V i)) :
    (realize hF hA hK L harch f).val (domainEquiv hA harch x) =
      (LocalLabels.ofLevels Lv ζ).geometric harch Z f ⟨G.indices L.V i, x⟩ :=
  level_domainEquiv Lv hA L harch f x

/-- Agreement for the designated auxiliary component in its original target coordinates. -/
theorem Target.realize_domainEquiv {S : Setting F} {d : S.Datum}
    {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character} (T : TransferSetup R ζ)
    {A : CentralDatum F (T.aux.H.component T.aux.index).G}
    (hF : FitsStatement F T.aux.H T.central.torus T.targetCharacter T.targetLevels)
    (hA : Matches T.central.torus T.targetCharacter T.aux.index A)
    (hK : ArchFits (coordinates T.targetLevels T.targetCharacter) T.aux.index A)
    (L : A.Level) (harch : ∀ w, Sum.inl w ∈ L.V) (g : T.target.At L.V)
    (x : T.central.torus.domain L.V (T.aux.H.indices L.V T.aux.index)) :
    (Target.realize T hF hA hK L harch g).val (domainEquiv hA harch x) =
      TargetLevels.geometric T harch g ⟨T.aux.H.indices L.V T.aux.index, x⟩ := by
  rw [TargetLevels.geometric_toLevels]
  exact level_domainEquiv T.targetLevels hA L harch _ x

private theorem eval_transport (Lv : TransferLevels G) (hA : Matches Z ζ i A)
    (M : A.Level) (e : M.V = V) (harch : ∀ w, Sum.inl w ∈ V)
    (f : (Lv.tests ζ).At V) (x : Z.domain V (G.indices V i)) :
    (coordinates Lv ζ).eval i (ofPlaces F (G.component i).G M.V
      (e.symm ▸ domainEquiv hA harch x : localDomain M.V A.Z).val) V f =
      (LocalLabels.ofLevels Lv ζ).geometric harch Z f ⟨G.indices V i, x⟩ := by
  subst V
  exact level_domainEquiv Lv hA M harch f x

/-- Reassembling the projected tuple on the geometric disjoint union gives
the original tensor evaluation on the entire height domain. -/
theorem geometric_atLevel {D : DiscreteSystem.{w} G} (L : D.Level) (Lv : TransferLevels G)
    (h : (coordinates Lv D.ζ).Fits L L.V) (f : (Lv.tests D.ζ).At L.V) :
    DiscreteDomain.geometric L (h.atLevel f) =
      (LocalLabels.ofLevels Lv D.ζ).geometric L.arch D.Z f := by
  funext y
  obtain ⟨⟨i, x⟩, rfl⟩ := (DiscreteDomain.reindex L).surjective y
  change DiscreteDomain.geometric L _ ⟨G.indices L.V i, x⟩ =
    (LocalLabels.ofLevels Lv D.ζ).geometric L.arch D.Z f ⟨G.indices L.V i, x⟩
  rw [DiscreteDomain.geometric_apply, h.atLevel_apply]
  exact eval_transport Lv (matches_component D i) (L.test i) (L.places i) L.arch f x

end Langlands.Stabilization.Ordinary.RealizedLevels
