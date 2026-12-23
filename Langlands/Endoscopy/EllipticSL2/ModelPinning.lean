import Langlands.Endoscopy.EllipticSL2.UpperRootModel
import Langlands.GroupScheme.Reductive.SpecialLinearPinningProof
import Langlands.GroupScheme.Reductive.TorusTransportPinning
import Langlands.GroupScheme.Reductive.GaloisPinningTransport
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleDiscrepancy

/-! # An oriented pinning from a binary special linear model over the ground field -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open SpecialLinear.FinSucc SpecialLinear.BinaryRoot
open scoped _root_.CategoryTheory.MonObj MatrixGroups

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (M : affinePoints G (CommAlgCat.of F K) →* SL(2, K))

local notation "A" => CommRingCat.of F
local notation "R" => CommRingCat.of K
local notation "bc" => algebraBaseMap F K
local notation "D" => splitTorus.commGroupScheme (Spec R) (ULift (Fin 1))
local notation "S" => SpecialLinear.groupScheme (Fin 2) R

private def underlyingIso {Z : Scheme} {T U : CommGroupScheme Z} (e : T ≅ U) :
    T.toGrp ≅ U.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg CommGroupScheme.groupHom e.hom_inv_id
  inv_hom_id := congrArg CommGroupScheme.groupHom e.inv_hom_id

/-- Transfer the based root datum, choosing its positive root to be the upper one. -/
theorem exists_upperRootModel_of_square
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (e : D ≅ (CommGroupScheme.baseChange bc).obj T)
    (Φ : S ≅ (GroupScheme.baseChange bc).obj G)
    (hs : diagonalTorus 1 R ≫ Φ.hom =
      CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange bc).map i)
    (hm : ∀ z : rationalPoints (S), M (basePoints F K G (z ≫ Φ.hom.hom.hom)) =
      rationalMatrixEquiv K z) :
    ∃ pin : GaloisPinningData F K G, Nonempty (UpperRootModel pin M) := by
  let T' := (CommGroupScheme.baseChange bc).obj T
  let i' : T'.toGrp ⟶ (GroupScheme.baseChange bc).obj G := (GroupScheme.baseChange bc).map i
  have hG := IsConnectedReductive.of_iso Φ.symm (SpecialLinear.isConnectedReductive K (Fin 2) 0)
  have hT : IsSplitTorus T'.toGrp := IsSplitTorus.of_iso (underlyingIso e).symm
    (isSplitTorus_diagonalTorus 1 K)
  have hi : IsMaximalTorus (T := T') i' := by
    apply IsMaximalTorus.of_eq_iso_comp_comp_iso (isMaximalTorus_diagonalTorus 1 K)
      (underlyingIso e).symm Φ
    rw [hs]
    exact ((underlyingIso e).inv_hom_id_assoc i').symm
  let := hG.isAffineHom
  obtain ⟨J, hJ, P, hP, hred, B, f, _, hroot, _⟩ := exists_coordinateRootDatum 1 K
  let a := f.symm 0
  have ha : P.root a.val = rootChar 1 K 0 1 := by
    rw [hroot, show f a = 0 from f.apply_symm_apply 0]
    rfl
  have hc := coroot_eq_corootChar hP ha
  have hP' : IsRootDatumOf (T := T') i' (torusTransportRootDatum e P) :=
    hP.torusTransport e Φ hs
  let pin : GaloisPinningData F K G := {
    torus := T
    inclusion := i
    isConnectedReductive := hG
    isSplitTorus := hT
    isMaximalTorus := hi
    rootIndex := J
    rootDatum := torusTransportRootDatum e P
    isRootDatum := hP'
    isReduced := torusTransportRootDatum_isReduced e P
    base := torusTransportBase e P B
    pinning := RootPinning.ofSplitMaximalTorus hG hT i' hi _ hP' (torusTransportBase e P B) }
  exact ⟨pin, ⟨⟨torusTransportSimpleEquiv e P B a, e, Φ, hs,
    congrArg (characterLattice.congr e) ha, congrArg (cocharacterLattice.congr e) hc, hm⟩⟩⟩

/-- Pass from the split model over `K` to the actual pullback of the ground group. -/
def binaryModelIso (K : Type) [Field K] [Algebra F K]
    (f : SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F) ≅ G) :
    SpecialLinear.groupScheme (Fin 2) (CommRingCat.of K) ≅
      (GroupScheme.baseChange (algebraBaseMap F K)).obj G :=
  (SpecialLinear.baseChangeModelIso (Fin 2) (algebraBaseMap F K)).symm ≪≫
    (GroupScheme.baseChange (algebraBaseMap F K)).mapIso f

omit [IsAffineHom G.X.hom] in
theorem binaryModelIso_square (f : SpecialLinear.groupScheme (Fin 2) A ≅ G) :
    diagonalTorus 1 R ≫ (binaryModelIso K f).hom =
      CommGroupScheme.groupHom (splitTorus.commBaseChangeIso bc (ULift (Fin 1))).inv ≫
        (GroupScheme.baseChange bc).map (diagonalTorus 1 A ≫ f.hom) := by
  let t := splitTorus.commBaseChangeIso bc (ULift (Fin 1))
  let E := SpecialLinear.baseChangeModelIso (Fin 2) bc
  have hs := SpecialLinearTitsCocycle.diagonalTorus_baseChange 1 bc
  have h : diagonalTorus 1 R ≫ E.inv = CommGroupScheme.groupHom t.inv ≫
      (GroupScheme.baseChange bc).map (diagonalTorus 1 A) := by
    rw [Iso.comp_inv_eq, Category.assoc, hs, ← Category.assoc]
    exact ((underlyingIso t).inv_hom_id_assoc _).symm
  rw [binaryModelIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h, Category.assoc,
    Functor.map_comp]
  rfl

/-- A ground-field isomorphism giving the prescribed point comparison
supplies an oriented model with its diagonal torus defined over the ground field. -/
theorem exists_upperRootModel_of_iso (f : SpecialLinear.groupScheme (Fin 2) A ≅ G)
    (hm : ∀ z : rationalPoints (S),
      M (basePoints F K G (z ≫ (binaryModelIso K f).hom.hom.hom)) = rationalMatrixEquiv K z) :
    ∃ pin : GaloisPinningData F K G, Nonempty (UpperRootModel pin M) :=
  exists_upperRootModel_of_square M (diagonalTorus 1 A ≫ f.hom)
    (splitTorus.commBaseChangeIso bc (ULift (Fin 1))).symm
    (binaryModelIso K f) (binaryModelIso_square f) hm

end Langlands.Endoscopy.EllipticSL2
