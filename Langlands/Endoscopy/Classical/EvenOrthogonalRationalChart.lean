import Langlands.Endoscopy.Classical.EvenOrthogonalTorus
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.SplitBCJacquetCell

/-! # Split rank and rational charts of quasi-split even special orthogonal groups -/

noncomputable section
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open scoped Matrix Classical
namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel
open GroupScheme Quaternionic Quaternionic.FirstKindInvolution Comparison
open Langlands.Endoscopy.Classification
universe u
variable {F : Type u} [Field F] [CharZero F] (m : ℕ) (d : Fˣ)
local instance : Nonempty (Coord m) := ⟨mid m⟩
local notation "J" => gramUnit m d
local notation "Q" => Units.val ((J)⁻¹)

private theorem form_transport (x y : Coord m → F) :
    form m d ((transport m F).symm x) ((transport m F).symm y) =
      x ⬝ᵥ (J).val *ᵥ y := by
  obtain ⟨u, rfl⟩ := (transport m F).surjective x
  obtain ⟨v, rfl⟩ := (transport m F).surjective y
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← gram_eval]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (coordEquiv m)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Equiv.sum_comp (coordEquiv m)]
  simp only [coordEquiv_apply, transport_apply, gramUnit_coord]

/-- The inverse Gram matrix identifies the row space with the quadratic space. -/
def rowToSpace : (Coord m → F) →ₗ[F] Space m F :=
  (transport m F).symm.toLinearMap.comp (Matrix.toLin' Q)

theorem rowToSpace_injective : Function.Injective (rowToSpace m d) := by
  intro x y h
  have he : Q *ᵥ x = Q *ᵥ y := (transport m F).symm.injective h
  have hi : (J).val * Q = 1 := (J).val_inv
  have hh := congrArg (fun w => (J).val *ᵥ w) he
  simpa only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] using hh

theorem rowToSpace_form (x y : Coord m → F) :
    form m d (rowToSpace m d x) (rowToSpace m d y) = (scalar F).sesqForm Q x y := by
  change form m d ((transport m F).symm (Q *ᵥ x)) ((transport m F).symm (Q *ᵥ y)) = _
  have hi : (J).val * Q = 1 := (J).val_inv
  rw [form_transport, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec,
    ← Matrix.vecMul_transpose, rowForm_symmetric, ← Matrix.dotProduct_mulVec,
    scalar_sesqForm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- A totally singular row subspace maps injectively to a totally isotropic
subspace of the original form. -/
theorem row_witt_le : (scalar F).quadraticWittIndex (rowForm m d) ≤ (form m d).wittIndex := by
  obtain ⟨W, hW, hw⟩ := (scalar F).exists_maximal_totallySingular (rowForm m d)
  rw [← hw, (Submodule.equivMapOfInjective _ (rowToSpace_injective m d) W).finrank_eq]
  apply EpsilonHermitianForm.finrank_le_wittIndex
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h := hW.sesqForm_polar_eq_zero hx hy
  rw [rowForm, scalar_polar_mk, rowForm_symmetric, sesqForm_add_matrix, ← two_mul] at h
  rw [rowToSpace_form]
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem rank_le_witt : splitRank (scheme m d) ≤ (form m d).wittIndex := by
  exact (splitRank_normOneIsometryGroup_le (rowForm m d)).trans
    (by exact_mod_cast row_witt_le m d)

theorem rank_le_binary (hd : ¬IsSquare d.val) : splitRank (scheme m d) ≤ m := by
  have h := rank_le_witt m d
  rwa [(geometry F m d).2.2.1 hd] at h

theorem rank_le_wing (z : {z : F // z ^ 2 = d.val}) : splitRank (scheme m d) ≤ ↑(m + 1) := by
  have h := rank_le_witt m d
  have hd : IsSquare d.val := ⟨z.val, by rw [← pow_two, z.2]⟩
  rwa [(geometry F m d).2.2.2 hd] at h

/-- The nonsplit rational chart, including the anisotropic binary torus. -/
def binaryChart (hd : ¬ IsSquare d.val) : LocalGroup.RationalChart F :=
  (Frame.binary m d).chart (rank_le_binary m d hd)

/-- A split rational chart for each choice of isotropic line in the binary plane. -/
def wingChart (z : {z : F // z ^ 2 = d.val}) : LocalGroup.RationalChart F :=
  (Frame.wing m z).chart (rank_le_wing m d z)

open scoped Langlands.PadicField.CanonicalLocalField
attribute [local instance] SplitBC.padic_charZero
variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) (d₀ : K.Carrierˣ)

/-- The connected nonsplit realization of the p-adic matrix group. -/
def binaryRealization (hd : ¬ IsSquare d₀.val) :
    CoTempered.RationalRealization K.Carrier (points m d₀) :=
  ⟨binaryChart m d₀ hd, equiv m d₀⟩

/-- The connected split realization of the p-adic matrix group. -/
def wingRealization (z : {z : K.Carrier // z ^ 2 = d₀.val}) :
    CoTempered.RationalRealization K.Carrier (points m d₀) :=
  ⟨wingChart m d₀ z, equiv m d₀⟩

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
