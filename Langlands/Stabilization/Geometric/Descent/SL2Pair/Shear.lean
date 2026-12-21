import Langlands.Stabilization.Geometric.Descent.SL2Pair.Levels
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Unipotence of the shear inside the descendant -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot
open Langlands.Endoscopy.EllipticSL2

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

set_option backward.isDefEq.respectTransparency false

section Ring

variable (R : Type u) [CommRing R]

/-- Forget the first factor and give the norm-one torus coordinate the value one. -/
def toSecond : group R ⟶ model R := (0 : factor R ⟶ (schemeTorus (-1 : R)).toGrp) ⊗ₘ 𝟙 (factor R)

open CategoryTheory.CartesianMonoidalCategory in
theorem toSecond_u : rationalPoints.map (toSecond R) (u R) = modelShear R := by
  let T := (schemeTorus (-1 : R)).toGrp
  let G := factor R
  have hp (v : rationalPoints (group R)) :
      productPointsEquiv T G _ (rationalPoints.map (toSecond R) v) =
        (1, (productPointsEquiv G G _ v).2) := by
    change productPointsEquiv T G _ (v ≫ ((1 : G.X ⟶ T.X) ⊗ₘ 𝟙 G.X)) = _
    apply Prod.ext <;> simp only [productPointsEquiv_fst, productPointsEquiv_snd,
      Category.assoc, tensorHom_fst, tensorHom_snd, MonObj.comp_one]
    erw [Category.comp_id]
  apply (productPointsEquiv T G _).injective
  rw [hp, modelShear, MulEquiv.apply_symm_apply]
  have hu : productPointsEquiv G G _ (u R) =
      ((rationalMatrixEquiv R).symm 1, (rationalMatrixEquiv R).symm (shear R)) := by
    unfold u coordinates
    rw [MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
    rfl
  rw [hu]

end Ring

section Field

variable (F : Type u) [Field F] [CharZero F] (hj : JordanStatement.{u})

include hj in
theorem modelShear_ne_one : modelShear F ≠ 1 := by
  intro he
  have h := modelι_shear F
  rw [he, map_one] at h
  exact (hj F).2.2.2.2.2.2.1 h.symm

include hj in
theorem modelShear_unipotent (n : Type) [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation (model F) n) :
    IsNilpotent ((ρ.rationalMatrix (modelShear F) : Matrix n n F) - 1) := by
  have hu := (hj F).2.2.2.2.2.2.2.1 n (ρ.restrict (toSecond F))
  rw [MatrixRepresentation.rationalMatrix_restrict] at hu
  rw [← toSecond_u]
  exact hu

end Field

variable (hG : IsConnectedReductive (group ℚ)) (hc : CentralizerStatement)
    (hj : JordanStatement.{0})

include hj in
theorem descendantShear_ne_one : descendantShear hG hc ≠ 1 := by
  intro he
  have h := descendantι_shear hG hc
  rw [he, map_one] at h
  exact (hj ℚ).2.2.2.2.2.2.1 h.symm

include hj in
theorem descendantShear_unipotent (n : Type) [Fintype n] [DecidableEq n]
    (ρ : MatrixRepresentation (descendant hG (c ℚ) (𝟙 _)) n) :
    IsNilpotent ((ρ.rationalMatrix (descendantShear hG hc) : Matrix n n ℚ) - 1) := by
  let e := ConnectedCentralizer.descendantIso hG (c ℚ) hc.2.2.2.1 (hc.2.2.2.2.2 hG).1
  have hm := modelShear_unipotent ℚ hj n (ρ.restrict e.inv)
  rw [MatrixRepresentation.rationalMatrix_restrict] at hm
  exact hm

end Langlands.Stabilization.Geometric.Descent.SL2Pair
