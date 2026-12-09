import Langlands.Covering.KazhdanPatterson.KPAdelicPowerCharacter
import Langlands.Covering.KazhdanPatterson.KPSimpleResidueCoroot

/-! # Signed Weyl words and simple coroots in the adelic cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global KTheory
open Matrix.SpecialLinearGroup (toGL)
open GroupScheme.GeneralLinear (diagonalMatrixUnits permGL)

attribute [local instance] trivialCoefficientAction

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n : ℕ} [NeZero n] {r : ℕ}
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- Dividing the adelic Weyl word on the left by the word at one gives the
adelic coroot lift at the inverse idèle. -/
def KPAdelicWeylRootLiftInvMulStatement : Prop :=
  (∀ a : A, a ^ n = 1) → ∀ {i j : Fin r} (hij : i ≠ j) (a : Ideles K),
    (kpAdelicWeylRootLift D hij 1)⁻¹ * kpAdelicWeylRootLift D hij a =
      kpAdelicCorootLift D hij a⁻¹

theorem kpAdelicWeylRootLift_inv_mul : KPAdelicWeylRootLiftInvMulStatement D := by
  intro hA i j hij a
  obtain ⟨w₁, hw₁, hw₁v⟩ := exists_kpAdelicWeylRootLift_family D hA hij 1
  obtain ⟨w, hw, hwv⟩ := exists_kpAdelicWeylRootLift_family D hA hij a
  obtain ⟨l, hl, hlv⟩ := exists_kpAdelicCorootLift_family D hA hij a⁻¹
  rw [← hw₁, ← hw, ← hl, ← map_inv, ← map_mul]
  apply congrArg D.coverMap
  apply RestrictedProduct.ext
  intro v
  have hn : (n : placeCompletion K v) ≠ 0 := by
    rw [← map_natCast (algebraMap K (placeCompletion K v)), map_ne_zero_iff _ (RingHom.injective _)]
    exact Nat.cast_ne_zero.mpr (NeZero.ne n)
  change (w₁ v)⁻¹ * w v = l v
  rw [hw₁v, hwv, hlv, map_one, map_inv]
  exact kpLocalWeylRootLift_inv_mul (D.localCocycle v) hA hn hij _

private theorem kpAdelicWeylRootLift_neg_one_eq_inv (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) :
    kpAdelicWeylRootLift D hij (-1) = (kpAdelicWeylRootLift D hij 1)⁻¹ := by
  have h := kpAdelicWeylRootLift_inv_mul D hA hij (1 : Ideles K)
  rw [inv_mul_cancel, inv_one, kpAdelicCorootLift] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- A function left invariant under the rational diagonal splitting has the
same value with the signed Weyl word or the inverse permutation lift on the left. -/
theorem kpAdelicSignedWeyl_apply (hA : ∀ a : A, a ^ n = 1)
    (σ : RationalGL K r →* E) (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
    {i j : Fin r} (hij : i ≠ j) {B : Type*} (f : E → B)
    (hf : ∀ (t : Fin r → Kˣ) (x : E), f (σ (diagonalMatrixUnits K t) * x) = f x)
    (x : E) :
    f (kpAdelicWeylRootLift D hij (-1) * x) =
      f ((σ (permGL K (Equiv.swap i j)))⁻¹ * x) := by
  let d (k : Fin r) : Kˣ := if k = i then -1 else 1
  have hmatrix : toGL (rootWeylMatrix i j hij (1 : Kˣ)) =
      permGL K (Equiv.swap i j) * diagonalMatrixUnits K d := by
    rw [toGL_rootWeylMatrix, GeneralLinear.monomialRepresentative]
    congr 1
    · apply Units.ext
      ext k l
      rw [GeneralLinear.permutation_entry, GroupScheme.GeneralLinear.coe_permGL,
        GroupScheme.GeneralLinear.permMatrix, Matrix.of_apply]
      exact if_congr eq_comm rfl rfl
    · apply Units.ext
      change Matrix.diagonal (fun k => (↑(if k = i then -(1 : Kˣ)⁻¹ else if k = j then 1 else 1) : K)) =
        Matrix.diagonal (fun k => (d k : K))
      simp [d]
  have hW : kpAdelicWeylRootLift D hij (1 : Ideles K) =
      σ (permGL K (Equiv.swap i j)) * σ (diagonalMatrixUnits K d) := by
    simpa only [map_one, hmatrix, map_mul] using kpAdelicWeylRootLift_rational D hA σ hσ hij (1 : Kˣ)
  rw [kpAdelicWeylRootLift_neg_one_eq_inv D hA, hW, mul_inv_rev, mul_assoc,
    ← map_inv σ (diagonalMatrixUnits K d), ← map_inv (diagonalMatrixUnits K) d, hf]

end Langlands.KazhdanPatterson
