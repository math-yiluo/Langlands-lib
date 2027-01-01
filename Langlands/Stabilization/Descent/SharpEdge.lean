import Langlands.Stabilization.Descent.RelativeTori
import Langlands.Stabilization.TwistedElliptic.PeriodicityOpen
import Langlands.Global.AdelicLocalInclusion

/-! # The auxiliary torus and the relative adelic edge -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NumberField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent.RelativeTori

open GroupScheme Global AdelicGroupPoints TwistedElliptic
open Langlands.AlgebraicGeometry.PointTopology

universe u

variable {F : Type u} [Field F] [NumberField F]
    {X Y B C : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The map of local points induced by a torus homomorphism. -/
def localMap (p : X.toGrp ⟶ Y.toGrp) (v : Place F) :
    PlaceGroupPoints F X.toGrp v →* PlaceGroupPoints F Y.toGrp v :=
  affinePointsTarget X.toGrp p (placeCompletion F v)

/-- Local smooth openness at a finite place in the evaluation topology. -/
private theorem open_finite [IsAffine X.toGrp.X.left] [IsAffine Y.toGrp.X.left]
    (p : X.toGrp ⟶ Y.toGrp) [Smooth p.hom.hom.left] (v : FinitePlace F) :
    IsOpenMap (localMap p (.inr v)) := by
  let : NontriviallyNormedField (FiniteCompletion F v) := AdelicSpaceLocalFields.normedField (𝓞 F) F v
  have hopen := isOpenMap_completeFieldCoefficientSmoothPointMap F (FiniteCompletion F v) p.hom.hom
  rw [schemePointTopology_eq_affine, schemePointTopology_eq_affine] at hopen
  let A := CommAlgCat.of F (FiniteCompletion F v)
  let : TopologicalSpace A := inferInstanceAs (TopologicalSpace (FiniteCompletion F v))
  let : TopologicalSpace (affinePoints X.toGrp A) := affinePointsTopologicalSpace X.toGrp A
  let : TopologicalSpace (affinePoints Y.toGrp A) := affinePointsTopologicalSpace Y.toGrp A
  let eX := affinePointsRingPointHomeomorph X.toGrp A
  let eY := affinePointsRingPointHomeomorph Y.toGrp A
  have he : (fun x => eY.symm (eX x ≫ p.hom.hom)) = affinePointsTarget X.toGrp p A := by
    funext x
    apply eY.injective
    rw [eY.apply_symm_apply]
    exact (affinePointsRingPointHomeomorph_postcomp X.toGrp A (H := Y.toGrp) p.hom.hom x).symm
  change IsOpenMap (affinePointsTarget X.toGrp p A)
  rw [← he]
  exact eY.symm.isOpenMap.comp (hopen.comp eX.isOpenMap)

/-- A surjective torus morphism induces an open map at every place, even
when the kernel has several components. -/
theorem isOpenMap_localMap (hX : IsTorus X.toGrp) (hY : IsTorus Y.toGrp)
    (p : X.toGrp ⟶ Y.toGrp) (hp : Surjective p.hom.hom.left) (v : Place F) :
    IsOpenMap (localMap p v) := by
  have := hX.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hY.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hX.smooth
  have := hY.smooth
  have : IsAffine X.toGrp.X.left := isAffine_of_isAffineHom X.toGrp.X.hom
  have : IsAffine Y.toGrp.X.left := isAffine_of_isAffineHom Y.toGrp.X.hom
  have : Smooth p.hom.hom.left := smooth_of_surjective_affineHom_charZero p
  cases v with
  | inl w => exact Periodicity.open_at_infinite p w
  | inr v => exact open_finite p v

/-- Local insertion is natural for the torus morphism. -/
theorem map_ofPlace [IsAffine X.toGrp.X.left] [IsAffine Y.toGrp.X.left]
    (p : X.toGrp ⟶ Y.toGrp) (v : Place F) (x : PlaceGroupPoints F X.toGrp v) :
    map F _ _ p (ofPlace F X.toGrp v x) = ofPlace F Y.toGrp v (localMap p v x) := by
  apply ext_atPlace F Y.toGrp
  intro w
  rw [atPlace_map]
  by_cases h : w = v
  · subst w
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    rfl
  rw [atPlace_ofPlace_of_ne F _ v w h, atPlace_ofPlace_of_ne F _ v w h, map_one]

variable (hB : IsTorus B.toGrp) (hC : IsTorus C.toGrp) (g : B.toGrp ⟶ C.toGrp)

/-- From the auxiliary torus to the relative adelic class group via `C`. -/
def sharpEdge (n : Y.toGrp ⟶ C.toGrp) :
    AdelicGroupPoints F Y.toGrp →ₜ* (pair hB hC g).classes.H0 where
  toMonoidHom := (pair hB hC g).classEdge.comp (map F _ _ n).toMonoidHom
  continuous_toFun := (pair hB hC g).continuous_classEdge.comp (map F _ _ n).continuous

/-- For a surjection with geometrically connected fibres the whole adelic
map is open, and so is its composite with the class edge. -/
theorem isOpenMap_sharpEdge (hY : IsTorus Y.toGrp) (n : Y.toGrp ⟶ C.toGrp)
    (hn : Surjective n.hom.hom.left) (hc : GeometricallyConnected n.hom.hom.left) :
    IsOpenMap (sharpEdge hB hC g n) := by
  have := hY.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hC.isConnectedReductive_of_fieldSplitting.isAffineHom
  have := hY.smooth
  have := hC.smooth
  have : IsAffine Y.toGrp.X.left := isAffine_of_isAffineHom Y.toGrp.X.hom
  have : IsAffine C.toGrp.X.left := isAffine_of_isAffineHom C.toGrp.X.hom
  have : Smooth n.hom.hom.left := smooth_of_surjective_affineHom_charZero n
  exact (pair hB hC g).isOpenMap_classEdge.comp
    (isOpenMap_of_smooth_surjective_geometricallyConnected n)

end Langlands.Stabilization.Descent.RelativeTori
