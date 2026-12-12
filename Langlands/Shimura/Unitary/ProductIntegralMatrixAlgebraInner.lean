import Langlands.Algebra.CentralSimple.UnitaryMatrixOrderRescaling
import Langlands.Shimura.Unitary.ProductMatrixAlgebraInner

/-! # Integral conjugators over products of valuation rings -/

noncomputable section

set_option autoImplicit false

namespace Langlands.MatrixAlgebra

variable {J : Type*} {L Γ : J → Type*} [∀ j, Field (L j)]
  [∀ j, LinearOrderedCommGroupWithZero (Γ j)] (v : ∀ j, Valuation (L j) (Γ j))
  {n : ℕ}

set_option quotPrecheck false in
local notation "A" => (∀ j, L j)
set_option quotPrecheck false in
local notation "O" => (∀ j, (v j).valuationSubring)
local notation "M" T:max => Matrix (Fin n) (Fin n) T

/-- Include the product of valuation rings in the product of their fields. -/
def productValuationInclusion : O →+* A where
  toFun x j := x j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem productValuationInclusion_injective : Function.Injective (productValuationInclusion v) :=
  fun _ _ h => funext fun j => Subtype.ext (congrFun h j)

/-- An algebra automorphism over a product of valued fields has an integral
conjugator if it preserves the product of the standard integral matrix rings. -/
theorem exists_integral_unit_conj_of_algEquiv_pi [Nonempty (Fin n)]
    (f : M A ≃ₐ[A] M A)
    (hf : ∀ X : M A, (∀ a b j, v j (X a b j) ≤ 1) → ∀ a b j, v j (f X a b j) ≤ 1) :
    ∃ U : (M O)ˣ, ∀ X : M A,
      f X = (productValuationInclusion v).mapMatrix (U : M O) * X *
        (productValuationInclusion v).mapMatrix (↑U⁻¹ : M O) := by
  classical
  obtain ⟨G, hG⟩ := exists_unit_conj_of_algEquiv_pi f
  let e (j : J) : M A →+* M (L j) := (Pi.evalRingHom L j).mapMatrix
  let G' (j : J) := Units.map (e j).toMonoidHom G
  have hsingle (j : J) (a b : Fin n) :
      e j (Matrix.single a b (1 : A)) = Matrix.single a b (1 : L j) := by
    change (Matrix.single a b (1 : A)).map (Pi.evalRingHom L j) = _
    rw [Matrix.map_single, map_one]
  have hintegral (j : J) (a b r s : Fin n) :
      v j (((G' j : M (L j)) * Matrix.single a b (1 : L j) *
        (↑(G' j)⁻¹ : M (L j))) r s) ≤ 1 := by
    have h := hf (Matrix.single a b (1 : A)) (by
      intro i k t
      simp only [Matrix.single_apply]
      split_ifs <;> simp) r s j
    rw [hG] at h
    have he : e j ((G : M A) * Matrix.single a b (1 : A) * (↑G⁻¹ : M A)) =
        (G' j : M (L j)) * Matrix.single a b (1 : L j) * (↑(G' j)⁻¹ : M (L j)) := by
      rw [map_mul, map_mul, hsingle]
      rfl
    rw [← he]
    exact h
  choose a ha hX hY using fun j => CentralSimple.UnitaryMatrixOrder.exists_integral_rescaling
    (v j) (G' j)⁻¹ (by simpa only [inv_inv] using hintegral j)
  let X : M A := a • (G : M A)
  let Y : M A := a⁻¹ • (↑G⁻¹ : M A)
  let X₀ : M O := fun r s j => ⟨X r s j, hY j r s⟩
  let Y₀ : M O := fun r s j => ⟨Y r s j, hX j r s⟩
  let ι : M O →+* M A := (productValuationInclusion v).mapMatrix
  have hι : Function.Injective ι := fun _ _ h =>
    Matrix.ext fun r s => productValuationInclusion_injective v
      (congrArg (fun Z : M A => Z r s) h)
  have hιX : ι X₀ = X := rfl
  have hιY : ι Y₀ = Y := rfl
  have ha₁ : a * a⁻¹ = 1 := funext fun j => mul_inv_cancel₀ (ha j)
  have ha₂ : a⁻¹ * a = 1 := funext fun j => inv_mul_cancel₀ (ha j)
  have hXY : X₀ * Y₀ = 1 := by
    apply hι
    rw [map_mul, hιX, hιY, map_one]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha₁, one_smul, G.mul_inv]
  have hYX : Y₀ * X₀ = 1 := by
    apply hι
    rw [map_mul, hιX, hιY, map_one]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha₂, one_smul, G.inv_mul]
  refine ⟨⟨X₀, Y₀, hXY, hYX⟩, fun Z => ?_⟩
  change f Z = X * Z * Y
  rw [hG]
  dsimp only [X, Y]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha₁, one_smul]

end Langlands.MatrixAlgebra
