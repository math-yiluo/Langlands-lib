import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductProof

/-! # Dual intertwiners and determinants of archimedean Weil presentations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean

namespace ArchimedeanDual

open FiniteRepresentation

variable {G : Type} [Group G]

private noncomputable def scalarDual (χ : G →* ℂˣ) :
    FiniteRepresentation.Equiv (FiniteRepresentation.of (characterRepresentation χ⁻¹))
      (dual (FiniteRepresentation.of (characterRepresentation χ))) where
  toLinearEquiv := (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change (y : ℂ) * ((χ⁻¹ g : ℂ) * (x : ℂ)) = ((χ g⁻¹ : ℂ) * y) * x
    rw [map_inv]
    change y * (((χ g)⁻¹ : ℂˣ).val * x) = (((χ g)⁻¹ : ℂˣ).val * y) * x
    ring

private noncomputable def addDual (A B : FiniteRepresentation ℂ G) :
    FiniteRepresentation.Equiv (sum (dual A) (dual B)) (dual (sum A B)) where
  toLinearEquiv := Module.dualProdDualEquivDual ℂ A B
  isIntertwining' _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

private noncomputable def emptyDual (G : Type) [Group G] [TopologicalSpace G] :
    FiniteRepresentation.Equiv (zeroRepresentation G).val (dual (zeroRepresentation G).val) where
  toLinearEquiv := LinearEquiv.ofSubsingleton (Fin 0 → ℂ) (Module.Dual ℂ (Fin 0 → ℂ))
  isIntertwining' _ := LinearMap.ext fun _ =>
    Subsingleton.elim (α := Module.Dual ℂ (Fin 0 → ℂ)) _ _

private noncomputable def planePairing : (ℂ × ℂ) ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ) :=
  let e := (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm
  (e.prodCongr e).trans (Module.dualProdDualEquivDual ℂ ℂ ℂ)

private theorem planePairing_apply (x y : ℂ × ℂ) :
    planePairing x y = y.1 * x.1 + y.2 * x.2 := rfl

private theorem planeInvariant (χ : ComplexWeil →ₜ* ℂˣ) (g : RealWeil) (x y : ℂ × ℂ) :
    planePairing (twoDimensionalAction χ⁻¹ g x) (twoDimensionalAction χ g y) = planePairing x y := by
  have cancel (u : ℂˣ) (b d : ℂ) :
      (u : ℂ) * b * (((u⁻¹ : ℂˣ) : ℂ) * d) = b * d := by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  rw [planePairing_apply, planePairing_apply, twoDimensionalAction_apply, twoDimensionalAction_apply]
  split
  · change (χ g.complexPart : ℂ) * y.2 * (↑(χ g.complexPart)⁻¹ * x.2) +
      ((χ (star g.complexPart) : ℂ) * (χ (-1) : ℂ) * y.1) *
        (↑(χ (star g.complexPart))⁻¹ * ↑(χ (-1))⁻¹ * x.1) = _
    rw [cancel, mul_assoc _ _ y.1, mul_assoc _ _ x.1, cancel, cancel, add_comm]
  · exact congrArg₂ (· + ·) (cancel _ _ _) (cancel _ _ _)

private noncomputable def inducedDual (χ : ComplexWeil →ₜ* ℂˣ) :
    FiniteRepresentation.Equiv (realInducedCharacter χ⁻¹).val
      (dual (realInducedCharacter χ).val) where
  toLinearEquiv := planePairing
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change planePairing (twoDimensionalAction χ⁻¹ g x) y =
      planePairing x (twoDimensionalAction χ g⁻¹ y)
    have h := planeInvariant χ g x (twoDimensionalAction χ g⁻¹ y)
    have hy (z : ℂ × ℂ) : twoDimensionalAction χ g (twoDimensionalAction χ g⁻¹ z) = z := by
      change (twoDimensionalAction χ g * twoDimensionalAction χ g⁻¹) z = z
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    exact (congrArg (planePairing (twoDimensionalAction χ⁻¹ g x)) (hy y).symm).trans h

private noncomputable def realBlockDual (x : RealBlock) :
    FiniteRepresentation.Equiv (dualRealBlock x).representation.val
      (dual x.representation.val) := by
  cases x with
  | character d => exact scalarDual (d.character.comp RealWeil.abelianCoordinate).toMonoidHom
  | induced d => exact inducedDual d.character

private noncomputable def complexModelDual (ds : List ComplexCharacterData) :
    FiniteRepresentation.Equiv (complexModel (ds.map ComplexCharacterData.inverse)).val
      (dual (complexModel ds).val) := by
  induction ds with
  | nil => exact emptyDual _
  | cons d ds ih =>
    exact (sumEquiv (scalarDual d.character.toMonoidHom) ih).trans
      (addDual d.representation.val (complexModel ds).val)

private noncomputable def realModelDual (xs : List RealBlock) :
    FiniteRepresentation.Equiv (realModel (xs.map dualRealBlock)).val
      (dual (realModel xs).val) := by
  induction xs with
  | nil => exact emptyDual _
  | cons x xs ih =>
    exact (sumEquiv (realBlockDual x) ih).trans (addDual x.representation.val (realModel xs).val)

private theorem det_scalar (χ : G →* ℂˣ) (g : G) :
    (FiniteRepresentation.of (characterRepresentation χ)).determinantCharacter g = χ g := by
  apply Units.ext
  change LinearMap.det ((χ g : ℂ) • LinearMap.id (R := ℂ) (M := ℂ)) = _
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

private theorem det_add (A B : FiniteRepresentation ℂ G) (g : G) :
    (sum A B).determinantCharacter g = A.determinantCharacter g * B.determinantCharacter g := by
  apply Units.ext
  exact LinearMap.det_prodMap (A.representation g) (B.representation g)

private theorem det_empty [TopologicalSpace G] (g : G) :
    (zeroRepresentation G).val.determinantCharacter g = 1 := by
  apply Units.ext
  exact LinearMap.det_id (A := ℂ) (M := Fin 0 → ℂ)

theorem det_realBlock (x : RealBlock) :
    x.representation.val.determinantCharacter RealWeil.j = x.determinant (-1) := by
  cases x with
  | character d =>
    change (FiniteRepresentation.of (characterRepresentation
      (d.character.comp RealWeil.abelianCoordinate).toMonoidHom)).determinantCharacter RealWeil.j =
      d.character (-1)
    rw [det_scalar]
    simp
  | induced d =>
    have hn : realToComplex (-1) = -1 := by
      apply Units.ext
      change ((((-1 : ℝˣ) : ℝ)) : ℂ) = _
      simp
    apply Units.ext
    change LinearMap.det (twoDimensionalAction d.character RealWeil.j) =
      (d.realInducedDeterminant (-1) : ℂ)
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two,
      ComplexCharacterData.coe_realInducedDeterminant, hn]
    simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

theorem det_realModel (xs : List RealBlock) :
    (realModel xs).val.determinantCharacter RealWeil.j =
      (xs.map fun x => x.determinant (-1)).prod := by
  induction xs with
  | nil => exact det_empty RealWeil.j
  | cons x xs ih =>
    rw [realModel_cons, continuousSum_val, det_add, det_realBlock, ih, List.map_cons, List.prod_cons]

theorem det_complexModel (ds : List ComplexCharacterData) :
    (complexModel ds).val.determinantCharacter (-1) =
      (ds.map fun d => d.character (-1)).prod := by
  induction ds with
  | nil => exact det_empty (-1 : ComplexWeil)
  | cons d ds ih =>
    rw [complexModel_cons, continuousSum_val, det_add, ih, List.map_cons, List.prod_cons]
    exact congrArg (· * _) (det_scalar d.character.toMonoidHom (-1))

end ArchimedeanDual

open ArchimedeanDual

universe u v

/-- Realize reflected block lists on the contragredient and compute the product
using the determinant of the original representation. -/
theorem archimedeanDual : ArchimedeanDualStatement.{u,v} := by
  constructor
  · intro V W P e
    let Q : ComplexPresentation W := ⟨P.blocks.map ComplexCharacterData.inverse,
      ((complexModelDual P.blocks).trans
        (FiniteRepresentation.dualEquiv P.intertwiner).symm).trans e⟩
    refine ⟨Q, rfl, fun a c hc h s => ?_⟩
    rw [← FiniteRepresentation.determinantCharacter_eq P.intertwiner, det_complexModel]
    exact archimedeanProduct.1 P.blocks a c hc h s
  · intro V W P e
    let Q : RealPresentation W := ⟨P.blocks.map dualRealBlock,
      ((realModelDual P.blocks).trans
        (FiniteRepresentation.dualEquiv P.intertwiner).symm).trans e⟩
    refine ⟨Q, rfl, fun a c hc h s => ?_⟩
    rw [← FiniteRepresentation.determinantCharacter_eq P.intertwiner, det_realModel]
    exact archimedeanProduct.2.1 P.blocks a c hc h s

end Langlands.Endoscopy.GenericIntertwining
