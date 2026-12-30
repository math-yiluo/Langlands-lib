import Langlands.Endoscopy.Weighted.DiagramOrbitCoordinates
import Langlands.Endoscopy.Weighted.DiagramFrameComponents
import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof
import Langlands.Endoscopy.Weighted.CentralizerConjugation

/-! # The fixed lattice and the barred torus of a matching frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison Nonstandard RealTorusSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option maxRecDepth 3800
attribute [local instance] twistedLeviTopology

namespace DiagramOriginalPinning.OrbitCoordinates
open DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient DiagramOriginalDirection.affineH
  DiagramOriginalDirection.finiteH

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {R M L A N H : BasedDatum.{0,0,0}} {Z : DiagramTorusMaps R M L A N}
  {P : DiagramRootTable Z} {J : DiagramPinned F (SeparableClosure F)}
  (W : E.OrbitCoordinates Z)
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
open DiagramUnramifiedCoordinatesProof DiagramUnramifiedSplittingProof

variable (V : DiagramFrame D)

/-- Cocharacter coordinates in the original reference torus. -/
def frameSource : R.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T) :=
  W.e.coweightEquiv.symm.trans E.coord

theorem frameSource_action (y : R.Y) : W.frameSource (diagramTwist (D := R) Z.θ y) =
    diagramPush ((𝔹).map D.α.asIso.hom) (W.frameSource y) := by
  rw [frameSource, LinearEquiv.trans_apply, W.twist, E.coord_action, LinearEquiv.trans_apply]

/-- Cocharacters of the fixed torus in the original lattice of the diagram. -/
def frameFixed : cocharacterLattice ((𝕋).obj V.W) →ₗ[ℤ] R.Y :=
  W.frameSource.symm.toLinearMap.comp
    (diagramPush ((𝔹).map V.w ≫ CommGroupScheme.groupHom V.referenceIso.hom))

theorem frameFixed_injective : Function.Injective (W.frameFixed V) := by
  have : Mono ((𝔹).map V.w).hom.hom := (V.fixed.baseChange (algebraBaseMap F Ω)).mono_hom
  exact W.frameSource.symm.injective.comp
    (push_comp_injective _ _ (push_injective _) (push_bijective V.referenceIso).1)

theorem frameFixed_image (y : R.Y) : y ∈ LinearMap.range (W.frameFixed V) ↔
    diagramTwist (D := R) Z.θ y = y := by
  refine fixed_image W.frameSource (diagramTwist (D := R) Z.θ) ((𝔹).map V.w)
    (CommGroupScheme.groupHom V.referenceIso.hom) (CommGroupScheme.groupHom V.referenceIso.inv)
    (congrArg Additive.toMul V.referenceIso.hom_inv_id)
    (congrArg Additive.toMul V.referenceIso.inv_hom_id) ((𝔹).map V.β.asIso.hom)
    ((𝔹).map D.α.asIso.hom) V.referenceIso_action ?_ ?_ W.frameSource_action y
  · rw [← Functor.map_comp, V.fixed.comp_eq]
  · intro g hg
    have : ConnectedSpace (Gm (Spec (CommRingCat.of Ω))).toGrp.X.left := isSplitTorus_gm.connectedSpace
    obtain ⟨g', hg'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed
      (V.fixed.baseChange (algebraBaseMap F Ω)) (CommGroupScheme.groupHom g)
      (congrArg CommGroupScheme.groupHom hg)
    exact ⟨Additive.ofMul g', Additive.toMul.injective hg'⟩

variable (C : DiagramAmbient P H J.datum)

/-- The integral fixed lattice determines the torus chart, even for a
matching frame with no unramified model. -/
theorem exists_barredIso : ∃ d : (𝕋).obj J.pin.torus ≅ (𝕋).obj V.W,
    ∀ y : J.datum.Y, W.frameFixed V (y ≫ d.hom) = C.g y := by
  have hr : LinearMap.range C.g = LinearMap.range (W.frameFixed V) := by
    ext x
    rw [C.fixed, W.frameFixed_image]
  let e := ((LinearEquiv.ofInjective C.g C.inj_g).trans (LinearEquiv.ofEq _ _ hr)).trans
    (LinearEquiv.ofInjective (W.frameFixed V) (W.frameFixed_injective V)).symm
  obtain ⟨d, hd⟩ := exists_iso_of_cocharacterEquiv
    (A := (𝕋).obj J.pin.torus) (C := (𝕋).obj V.W) J.pin.isSplitTorus
    (GaloisPinningData.isSplitTorus_separableClosure V.W V.torus) e
  refine ⟨d, fun y => ?_⟩
  rw [hd y]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (W.frameFixed V) (W.frameFixed_injective V)).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hr) (LinearEquiv.ofInjective C.g C.inj_g y)))

/-- The barred pinned torus in the moving frame. -/
def barredIso : (𝕋).obj J.pin.torus ≅ (𝕋).obj V.W := (W.exists_barredIso V C).choose

theorem barredIso_eq (y : J.datum.Y) : W.frameFixed V (y ≫ (W.barredIso V C).hom) = C.g y :=
  (W.exists_barredIso V C).choose_spec y

theorem barredIso_unique (d : (𝕋).obj J.pin.torus ≅ (𝕋).obj V.W)
    (h : ∀ y : J.datum.Y, W.frameFixed V (y ≫ d.hom) = C.g y) :
    d = W.barredIso V C := by
  apply Iso.ext
  apply J.pin.isSplitTorus.hom_ext_of_cocharacters_over_field
  intro y
  exact W.frameFixed_injective V ((h y).trans (W.barredIso_eq V C y).symm)

/-- The fixed torus of the frame, viewed inside the geometric pinning. -/
def frameMap (E : DiagramOriginalPinning T) (V : DiagramFrame D) : (𝕋).obj V.W ⟶ E.pin.torus :=
  Additive.ofMul ((𝔹).map V.w ≫ CommGroupScheme.groupHom (V.referenceIso ≪≫ E.chart).hom)

theorem frameMap_eq (y : cocharacterLattice ((𝕋).obj V.W)) :
    cocharacterMapInt (frameMap E V) y = W.e.coweightEquiv.symm (W.frameFixed V y) := by
  refine Eq.trans ?_ (E.coord_chart _).symm
  change _ = W.frameSource (W.frameSource.symm (diagramPush
    ((𝔹).map V.w ≫ CommGroupScheme.groupHom V.referenceIso.hom) y)) ≫ E.chart.hom
  rw [LinearEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  change CommGroupScheme.groupHom y ≫ (𝔹).map V.w ≫ CommGroupScheme.groupHom V.referenceIso.hom ≫
    CommGroupScheme.groupHom E.chart.hom =
      (CommGroupScheme.groupHom y ≫ (𝔹).map V.w ≫ CommGroupScheme.groupHom V.referenceIso.hom) ≫
        CommGroupScheme.groupHom E.chart.hom
  rw [Category.assoc, Category.assoc]

theorem barredIso_coord (y : J.datum.Y) :
    cocharacterMapInt ((W.barredIso V C).hom ≫ frameMap E V) y = W.e.coweightEquiv.symm (C.g y) := by
  change y ≫ (W.barredIso V C).hom ≫ _ = _
  rw [← Category.assoc, ← W.barredIso_eq V C y]
  exact W.frameMap_eq V _

end DiagramOriginalPinning.OrbitCoordinates
end Langlands.Endoscopy.Weighted
