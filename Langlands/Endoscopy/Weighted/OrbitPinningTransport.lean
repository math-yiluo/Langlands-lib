import Langlands.Endoscopy.Weighted.LieSplitting
import Langlands.Endoscopy.Weighted.OrbitTransport

/-! # Transport of the splitting class and the Lie base value -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSplitting

open StableOrbit LocalDuality TwistedConjugacy LieOrbitFactor

variable {Γ S S' Y Y' A A' : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group S] [Group S'] [MulDistribMulAction Γ S] [MulDistribMulAction Γ S']
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y]
  [MulAction Γ Y'] [MulAction S' Y'] [SMulDistribClass Γ S' Y']
  {x : MulAction.fixedPoints Γ Y} {x' : MulAction.fixedPoints Γ Y'}
  [CommGroup A] [MulDistribMulAction Γ A] [CommGroup A'] [MulDistribMulAction Γ A']
  (p : LieSplitting S x A) (q : LieSplitting S' x' A')
  {χ : LocallyConstantH1 Γ A →* ℂˣ} {χ' : LocallyConstantH1 Γ A' →* ℂˣ}
  {L L' : ℂˣ} (τ : Transport (p.orbit χ L) (q.orbit χ' L'))

/-- A rational change of pinning on the left and a change by a stabilizer
    element on the right. The latter conjugates the Springer representatives. -/
structure PinningChange where
  u : S'
  fixed : ∀ σ : Γ, σ • u = u
  b : isotropy S' x'
  pin : q.g = u * τ.group p.g * b.val
  coroot : ∀ σ, q.r σ = τ.stabilizer (p.r σ)
  springer : ∀ σ, q.n σ = b.val⁻¹ * τ.group (p.n σ) * b.val

namespace PinningChange

variable {p q τ} (B : PinningChange p q τ)

include q in
private theorem commute (b c : isotropy S' x') : b.val * c.val = c.val * b.val := by
  have h : b * c = c * b := q.e.injective (by rw [map_mul, map_mul, mul_comm])
  exact congrArg Subtype.val h

theorem raw (σ : Γ) :
    q.raw σ = B.b⁻¹ * τ.stabilizer (p.raw σ) * σ • B.b := by
  apply Subtype.ext
  change (q.r σ).val * q.n σ * (q.g⁻¹ * σ • q.g) =
    B.b.val⁻¹ * τ.group ((p.r σ).val * p.n σ * (p.g⁻¹ * σ • p.g)) * σ • B.b.val
  have hc : (q.r σ).val * B.b.val⁻¹ = B.b.val⁻¹ * (q.r σ).val :=
    commute (q := q) (q.r σ) (B.b⁻¹)
  rw [B.springer, ← mul_assoc (q.r σ).val, ← mul_assoc (q.r σ).val, hc, B.coroot,
    B.pin, smul_mul', smul_mul', B.fixed, ← τ.rational, map_mul, map_mul, map_mul, map_inv]
  change B.b.val⁻¹ * τ.group (p.r σ).val * _ * _ * _ = _
  group

theorem inverse (σ : Γ) :
    q.inverse.val σ = (q.e B.b) * τ.coeff (p.inverse.val σ) * σ • (q.e B.b)⁻¹ := by
  change (q.e (q.raw σ))⁻¹ = _ * τ.coeff (p.e (p.raw σ))⁻¹ * _
  have he : τ.coeff (p.e (p.raw σ)) = q.e (τ.stabilizer (p.raw σ)) :=
    τ.coeff_apply _
  rw [B.raw, map_inv, he, map_mul, map_mul, map_inv, q.he, smul_inv']
  simp only [mul_inv_rev, inv_inv]
  ac_rfl

include B in
theorem inverse_class :
    mapContinuousH1Hom τ.coeff τ.coeff_action (lcClass p.inverse p.inverse_lc) =
      lcClass q.inverse q.inverse_lc := by
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨(q.e B.b)⁻¹, fun σ => ?_⟩
  rw [inv_inv]
  exact B.inverse σ

include B in
theorem pairing (hχ : τ.PullsCharacter) :
    χ' (lcClass q.inverse q.inverse_lc) = χ (lcClass p.inverse p.inverse_lc) := by
  rw [← B.inverse_class]
  exact DFunLike.congr_fun hχ _

include B in
theorem base_eq (hχ : τ.PullsCharacter) (hL : L' = L) :
    (q.orbit χ' L').base = (p.orbit χ L).base :=
  congrArg₂ (· * ·) hL (B.pairing hχ)

include B in
theorem factor_eq (hχ : τ.PullsCharacter) (hL : L' = L) (g : Transporter S x) :
    (q.orbit χ' L').factor (τ.point (g.val • x.val)) = (p.orbit χ L).factor (g.val • x.val) :=
  τ.factor_eq hχ (B.base_eq hχ hL) g

end PinningChange
end Langlands.Endoscopy.Weighted.LieSplitting
