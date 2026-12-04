import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Langlands.Representation.Archimedean.RelativeCohomologyRestriction

/-! # Removing the positive scalar from a Harris relative cohomology group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (I : Type*) [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "G" => HarrisRealGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "P" => harrisPair n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "incG" => harrisUnitaryCompactInclusion n I d
local notation "incL" => harrisUnitaryLieInclusion n I
local notation "projL" => harrisUnitaryLieProjection n I
local notation "z" => harrisSplitCentralScalar n I d

/-- Inclusion of the norm-one group and Lie algebra defines restriction on relative cochains. -/
def harrisUnitaryPairInclusion : (Q).RelativePairHom P where
  groupHom := incG
  lieHom := incL
  map_kAlgebra _ hX := hX
  map_ad k X := harrisUnitaryLieInclusion_ad n I d k.1 X

private theorem harrisAd_factor (k : G) (X : HarrisLieAlgebra n I) :
    (harrisAd n I d k X).factor = X.factor := by
  rw [harrisAd_apply, ← map_inv]
  change (1 : ℂ) * X.factor * 1 = X.factor
  rw [one_mul, mul_one]

private theorem harrisAd_splitCentralScalar (r : ℝˣ) :
    harrisAd n I d (z r) = 1 := by
  apply LinearMap.ext
  intro X
  apply HarrisLieAlgebra.ext
  · exact harrisAd_factor n I d _ X
  · rw [matrices_harrisAd, ← map_inv]
    change (algebraMap ℝ M (r : ℝ)) * X.matrices * algebraMap ℝ M (r⁻¹ : ℝˣ).val = X.matrices
    rw [Algebra.commutes, mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one, mul_one]

private theorem harrisUnitaryLieProjection_mem_kAlgebra (X : HarrisLieAlgebra n I)
    (hX : X ∈ (P).kAlgebra) : projL X ∈ (Q).kAlgebra := by
  let J := signatureMatrix n (n - 1)
  let c := X.factor / 2
  change X.matrices d * J = J * X.matrices d at hX
  change (X.matrices d - c • (1 : Matrix (Fin n) (Fin n) ℂ)) * J =
    J * (X.matrices d - c • (1 : Matrix (Fin n) (Fin n) ℂ))
  rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hX]

variable (hn : 0 < n)

local notation "projG" => harrisKInfinityUnitaryProjection n I d hn

private theorem harrisAd_unitaryProjection (k : K∞) :
    harrisAd n I d ((σ).unitaryInclusion (projG k).1) = harrisAd n I d k.1 := by
  rw [harrisKInfinityUnitaryProjection_inclusion, ← map_inv z, map_mul,
    harrisAd_splitCentralScalar, one_mul]

/-- The norm-one projections on the stabilizer and Lie algebra are compatible with
the stabilizer Lie subalgebras and adjoint actions. -/
def harrisUnitaryPairProjection : (P).RelativePairHom Q where
  groupHom := projG
  lieHom := projL
  map_kAlgebra := harrisUnitaryLieProjection_mem_kAlgebra n I d
  map_ad k X := by
    have h := harrisUnitaryLieInclusion_ad n I d (projG k).1 (projL X)
    rw [harrisAd_unitaryProjection n I d hn k] at h
    have hm := congrArg HarrisLieAlgebra.matrices h
    change (HarrisUnitaryGroup.adjoint n I d (projG k).1 (projL X)).matrices =
      (harrisAd n I d k.1 (incL (projL X))).matrices at hm
    apply HarrisUnitaryLieAlgebra.ext
    change (harrisAd n I d k.1 X).matrices -
        ((harrisAd n I d k.1 X).factor / 2) • (1 : M) =
      (HarrisUnitaryGroup.adjoint n I d (projG k).1 (projL X)).matrices
    rw [hm, harrisAd_factor, matrices_harrisAd, matrices_harrisAd]
    change k.1.1.1.val * X.matrices * (k.1⁻¹).1.1.val - (X.factor / 2) • (1 : M) =
      k.1.1.1.val * (X.matrices - (X.factor / 2) • (1 : M)) * (k.1⁻¹).1.1.val
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    change _ = _ - (X.factor / 2) • (k.1.1.1 * k.1.1.1⁻¹).val
    rw [mul_inv_cancel, Units.val_one]

omit [DecidableEq I] in
/-- The difference between a Lie element and its included norm-one projection is scalar. -/
theorem harrisLie_sub_unitaryProjection (X : HarrisLieAlgebra n I) :
    X - incL (projL X) = (X.factor / 2) • harrisSplitCentralLieGenerator n I := by
  apply HarrisLieAlgebra.ext
  · change X.factor - 0 = (X.factor / 2) * 2
    ring
  · change X.matrices - (X.matrices - (X.factor / 2) • (1 : M)) = (X.factor / 2) • (1 : M)
    abel

/-- An element of the stabilizer factors into its included compact projection and a scalar. -/
theorem harrisKInfinity_compact_mul_scalar (k : K∞) :
    incG (projG k) * ⟨z (harrisAbsMultiplierRoot n I d k.1),
      harrisSplitCentralScalar_mem n I d _⟩ = k := by
  apply Subtype.ext
  let r := harrisAbsMultiplierRoot n I d k.1
  change (σ).unitaryInclusion (projG k).1 * z r = k.1
  rw [harrisKInfinityUnitaryProjection_inclusion, mul_assoc,
    ← (harrisSplitCentralScalar_commute n I d r k.1).eq, inv_mul_cancel_left]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (harrisKInfinity n I d) V) (π : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)

private theorem harrisUnitaryPairProjection_groupAction
    (hρ : ∀ r : ℝˣ, 0 < (r : ℝ) → ρ ⟨z r, harrisSplitCentralScalar_mem n I d r⟩ = 1)
    (k : K∞) : ρ k = ρ (incG (projG k)) := by
  let r := harrisAbsMultiplierRoot n I d k.1
  have hr : 0 < (r : ℝ) := Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))
  have h := congrArg ρ (harrisKInfinity_compact_mul_scalar n I d hn k)
  rw [map_mul, hρ r hr, mul_one] at h
  exact h.symm

omit [DecidableEq I] in
private theorem harrisUnitaryPairProjection_lieAction
    (hπ : π (harrisSplitCentralLieGenerator n I) = 0) (X : HarrisLieAlgebra n I) :
    π X = π (incL (projL X)) := by
  have h := congrArg π (harrisLie_sub_unitaryProjection n I X)
  rw [map_sub, map_smul, hπ, smul_zero] at h
  exact sub_eq_zero.mp h

private theorem harrisUnitaryPairProjection_sub_mem_kAlgebra (X : HarrisLieAlgebra n I) :
    X - incL (projL X) ∈ (P).kAlgebra := by
  rw [harrisLie_sub_unitaryProjection]
  apply (harrisKAlgebra n I d).smul_mem
  change (1 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 1
  rw [one_mul, mul_one]

/-- If the positive scalar group and its infinitesimal generator act trivially on the
coefficients, restriction identifies Harris cohomology with norm-one cohomology. -/
def harrisUnitaryRelativeCohomologyEquiv
    (hρ : ∀ r : ℝˣ, 0 < (r : ℝ) → ρ ⟨z r, harrisSplitCentralScalar_mem n I d r⟩ = 1)
    (hπ : π (harrisSplitCentralLieGenerator n I) = 0) (i : ℕ) :
    (P).cohomology ρ π i ≃ₗ[ℂ] (Q).cohomology (ρ.comp incG) (π.comp incL) i :=
  cohomologyEquivOfSplitProjection (ρ := ρ) (π := π) (ρ' := ρ.comp incG) (π' := π.comp incL)
    (harrisUnitaryPairProjection n I d hn) (harrisUnitaryPairProjection_groupAction n I d hn ρ hρ)
    (harrisUnitaryPairProjection_lieAction n I π hπ) (harrisUnitaryPairInclusion n I d)
    (fun _ => rfl) (fun _ => rfl) (harrisUnitaryLieProjection_inclusion n I)
    (harrisUnitaryPairProjection_sub_mem_kAlgebra n I d) i

end Langlands.Shimura
