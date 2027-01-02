import Langlands.Endoscopy.Weighted.DiagramFrameLattice
import Langlands.Endoscopy.Weighted.PinnedFrameMatch
import Langlands.Endoscopy.Weighted.DiagramDoubleFibre
import Langlands.Endoscopy.Weighted.DiagramRootChart

/-! # The geometric root chart of a matching frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus.OrbitMatch
open GroupScheme GaloisPointComparison Nonstandard RealTorusSpace
open Langlands.Endoscopy.Weighted.Unramified
open DiagramUnramifiedCoordinatesProof DiagramOriginalPinning.OrbitCoordinates
attribute [local instance] diagramTopology twistedLeviTopology affineH affineS affineW affineU
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M a h b g : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {L : DiagramLieData M a h b g} {V : P.PinTorus I M k} (Q : V.OrbitMatch E L)
local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

def fixedCoords : g.datum.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj P.W) :=
  LinearEquiv.ofBijective _ (push_bijective (Q.coord.barredIso P L.C))

theorem fixedCoords_eq (y : g.datum.Y) :
    Q.coord.frameFixed P (Q.fixedCoords y) = L.C.g y := Q.coord.barredIso_eq P L.C y

/-- The ordinary action on the frame fixed torus, in the barred coordinates. -/
def frameAction : Representation ℤ Gal(Ω/F) g.datum.Y where
  toFun σ := Q.fixedCoords.symm.toLinearMap.comp
    ((cocharacterLattice.galoisRepresentation F Ω P.W σ).comp Q.fixedCoords.toLinearMap)
  map_one' := by
    ext y
    simp
  map_mul' σ τ := by
    ext y
    simp

theorem fixed_action (σ : Gal(Ω/F)) (y : g.datum.Y) :
    Q.fixedCoords (Q.frameAction σ y) =
      cocharacterLattice.galoisRepresentation F Ω P.W σ (Q.fixedCoords y) :=
  Q.fixedCoords.apply_symm_apply _

theorem ref_character (χ : M.datum.X) :
    Q.coord.d χ = characterLattice.congr P.d (V.coord χ) := by
  rw [Q.quotient, characterLattice.congr_apply, PinTorus.coord, characterLattice.congr_apply]
  exact Category.assoc _ _ _

theorem fixed_pair (χ : M.datum.X) (y : g.datum.Y) :
    M.datum.datum.toLinearMap χ (L.T.π (L.C.g y)) =
      latticePairing _ (V.coord χ) (diagramPush ((𝔹).map (P.w ≫ P.π)) (Q.fixedCoords y)) := by
  have hp : (𝔹).map P.π =
      CommGroupScheme.groupHom P.referenceIso.hom ≫ D.ξ ≫ CommGroupScheme.groupHom P.d.inv := by
    rw [P.compare]
    exact (Category.assoc _ _ _).symm
  have hs := square_aux ((𝔹).map P.w) ((𝔹).map P.π) ((𝔹).map (P.w ≫ P.π))
    (CommGroupScheme.groupHom P.referenceIso.hom) D.ξ (CommGroupScheme.groupHom P.d.hom)
    (CommGroupScheme.groupHom P.d.inv) (Functor.map_comp _ _ _) hp
    (congrArg Additive.toMul P.d.inv_hom_id) (Q.fixedCoords y)
  rw [← Q.coord.projection, Q.ref_character]
  have he : Q.coord.frameSource (L.C.g y) =
      diagramPush ((𝔹).map P.w ≫ CommGroupScheme.groupHom P.referenceIso.hom) (Q.fixedCoords y) := by
    rw [← Q.fixedCoords_eq]
    exact Q.coord.frameSource.apply_symm_apply _
  change latticePairing _ _ (diagramPush D.ξ (Q.coord.frameSource (L.C.g y))) = _
  rw [he, hs]
  exact latticePairing_congr P.d _ _

theorem dual (σ : Gal(Ω/F)) (χ : M.datum.X) (y : g.datum.Y) :
    M.datum.datum.toLinearMap
      (V.coord.symm (characterLattice.galoisRepresentation F Ω P.U σ (V.coord χ)))
        (L.T.π (L.C.g y)) =
      M.datum.datum.toLinearMap χ (L.T.π (L.C.g (Q.frameAction σ⁻¹ y))) := by
  rw [Q.fixed_pair, Q.fixed_pair, AddEquiv.apply_symm_apply, Q.fixed_action]
  have he := cocharacterLattice.galoisRepresentation_postcompose F Ω
    (G := P.W) (H := P.U) (Additive.ofMul (P.w ≫ P.π)) σ⁻¹ (Q.fixedCoords y)
  have hp := latticePairing_galoisRepresentation_right F Ω P.U σ⁻¹ (V.coord χ)
    (diagramPush ((𝔹).map (P.w ≫ P.π)) (Q.fixedCoords y))
  rw [inv_inv] at hp
  exact hp.symm.trans (congrArg (latticePairing _ (V.coord χ)) he)

def rootChart (hb : L.T.θ.indexEquiv '' L.D.simple = L.D.simple) :
    DiagramRootChart L.C Ω P.U where
  coord := V.coord
  act := Q.frameAction
  dual := Q.dual
  norms α := (DiagramAmbientRegular.existsUnique_norm L.T α).exists
  period _ _ _ h := L.C.double_period hb h

end Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus.OrbitMatch
