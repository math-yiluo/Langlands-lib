import Langlands.Endoscopy.EllipticSL2.ScaledRoots
import Langlands.Endoscopy.EllipticSL2.UpperRootVector
import Langlands.Endoscopy.EllipticSL2.UpperRootValue

/-! # From a split model with an oriented root to upper pinning coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open SpecialLinear.FinSucc SpecialLinear.BinaryRoot Matrix.SpecialLinearGroup
open scoped _root_.CategoryTheory.MonObj MatrixGroups

variable {K : Type} [Field K]

/-- Equivariance of an additive homomorphism across an isomorphism of torus inclusions. -/
theorem equivariant_of_square {G H : GroupScheme (Spec (CommRingCat.of K))}
    {T S : CommGroupScheme (Spec (CommRingCat.of K))}
    {i : T.toGrp ⟶ G} {j : S.toGrp ⟶ H} (e : T ≅ S) (Φ : G ≅ H)
    (h : i ≫ Φ.hom = CommGroupScheme.groupHom e.hom ≫ j)
    {x : AdditiveGroup K ⟶ G} {α : characterLattice T}
    (hx : VectorGroup.IsTorusEquivariant i x α) :
    VectorGroup.IsTorusEquivariant j (x ≫ Φ.hom) (characterLattice.congr e α) := by
  intro Z t c
  let u := t ≫ (CommGroupScheme.groupHom e.inv).hom.hom
  have ht : (u ≫ i.hom.hom) ≫ Φ.hom.hom.hom = t ≫ j.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom, ← Category.assoc]
    unfold u
    rw [← comp_groupHom_comp, e.inv_hom_id]
    change (t ≫ 𝟙 _) ≫ _ = _
    rw [Category.comp_id]
  have hc : VectorGroup.charValue (characterLattice.congr e α) Z t =
      VectorGroup.charValue α Z u := by
    rw [VectorGroup.charValue, characterLattice.congr_apply, comp_groupHom_comp]
    rfl
  have he := congrArg (fun z => z ≫ Φ.hom.hom.hom) (hx Z u c)
  simp only [MonObj.mul_comp, GrpObj.inv_comp, ht] at he
  rw [hc, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  exact he

variable {F : Type} [Field F] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (pin : GaloisPinningData F K G) (M : affinePoints G (CommAlgCat.of F K) →* SL(2, K))

local notation "p" => pin.toSplitPinning
local notation "b" => basePoints F K G
local notation "R" => CommRingCat.of K
local notation "bc" => algebraBaseMap F K

/-- An identification with the split binary model, respecting the torus,
the ordered positive root and the point representation. -/
structure UpperRootModel where
  a : (p).base.support
  e : splitTorus.commGroupScheme (Spec R) (ULift (Fin 1)) ≅ (p).torus
  Φ : SpecialLinear.groupScheme (Fin 2) R ≅ (GroupScheme.baseChange bc).obj G
  square : diagonalTorus 1 R ≫ Φ.hom = CommGroupScheme.groupHom e.hom ≫ (p).inclusion
  root : (p).rootDatum.root a = characterLattice.congr e (rootChar 1 K 0 1)
  coroot : (p).rootDatum.coroot a = cocharacterLattice.congr e (corootChar 1 K 0 1)
  matrix : ∀ z : rationalPoints (SpecialLinear.groupScheme (Fin 2) R),
    M (b (z ≫ Φ.hom.hom.hom)) = rationalMatrixEquiv K z

namespace UpperRootModel

variable {pin M} (m : UpperRootModel pin M)

theorem diagonal (v : Kˣ) :
    M (b (pinnedCorootPoint pin m.a.val v ≫ (p).inclusion.hom.hom)) =
      diag2 (v : K) v.ne_zero := by
  rw [pinnedCorootPoint_eq, m.coroot, cocharacterLattice.congr_apply, comp_groupHom_comp,
    Category.assoc _ (CommGroupScheme.groupHom m.e.hom).hom.hom, ← Grp.comp_hom_hom,
    ← m.square, Grp.comp_hom_hom, ← Category.assoc, m.matrix, Category.assoc,
    rationalMatrix_corootChar]

/-- The scaled elementary map in the given group. -/
def line {i j : Fin 2} (hij : i ≠ j) (s : K) := scaledRoot hij s ≫ m.Φ.hom

theorem matrix_line {i j : Fin 2} (hij : i ≠ j) (s c : K) :
    M (b (rootPoint (m.line hij s) c)) = transvection hij (s * c) := by
  rw [line, rootPoint, Grp.comp_hom_hom, ← Category.assoc, m.matrix]
  exact rationalMatrix_scaledRoot hij s c

/-- Choose the upper root vector with scaling `t`, and the inverse scaling
for the opposite root map. -/
def coordinates [CharZero K] (t : Fˣ) :
    Σ q : RootPinning (p).inclusion (p).rootDatum (p).base,
      UpperRootCoordinates {pin with pinning := q} M t m.a := by
  let s := algebraMap F K t
  have up : (0 : Fin 2) ≠ 1 := by decide
  have lo : (1 : Fin 2) ≠ 0 := by decide
  apply normalizeUpperCoordinates pin M t m.a (m.line up s) (m.line lo s⁻¹) m.diagonal
  · rw [m.root]
    exact equivariant_of_square m.e m.Φ m.square (scaledRoot_equivariant up s)
  · rw [m.root, ← (characterLattice.congr m.e).map_neg (rootChar 1 K 0 1)]
    exact equivariant_of_square m.e m.Φ m.square (scaledRoot_lower_equivariant s⁻¹)
  · rw [m.matrix_line, mul_one, transvection_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s]
  · rw [m.matrix_line, mul_neg_one, transvection_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s]

end UpperRootModel
end Langlands.Endoscopy.EllipticSL2
