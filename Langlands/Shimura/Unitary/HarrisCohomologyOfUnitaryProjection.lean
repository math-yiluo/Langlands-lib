import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Representation.Archimedean.RelativeCohomologyPullback

/-! # Relative cohomology along the unitary projection of the Harris pair -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

universe v

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ) (I : Type v) [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "Gℝ" => HarrisRealGroup n I d
local notation "Uℝ" => HarrisUnitaryGroup n I d
local notation "K∞" => harrisKInfinity n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "g" => HarrisLieAlgebra n I
local notation "u" => HarrisUnitaryLieAlgebra n I
local notation "P" => harrisPair n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "pl" => harrisUnitaryLieProjection n I
local notation "il" => harrisUnitaryLieInclusion n I
local notation "ik" => harrisUnitaryCompactInclusion n I d

/-- The two descriptions of the compact subgroup of the real unitary group coincide. -/
theorem harrisUnitaryCompact_eq_harrisUnitaryK :
    harrisUnitaryCompact n I d = harrisUnitaryK n I d := by
  ext x
  change (σ).unitaryInclusion x ∈ K∞ ↔ x ∈ harrisUnitaryK n I d
  exact ⟨fun h => harrisKInfinity_commute n I d h,
    fun h => mem_harrisKInfinity_of_commute d h⟩

private theorem harrisAd_splitCentralScalar (t : ℝˣ) :
    harrisAd n I d (harrisSplitCentralScalar n I d t) = 1 := by
  apply LinearMap.ext
  intro X
  let a := harrisLieUnit n I d (harrisSplitCentralScalar n I d t)
  have h : Commute (a : g) X := by
    change (a : g) * X = X * a
    apply HarrisLieAlgebra.ext
    · change (1 : ℂ) * X.factor = X.factor * 1
      rw [one_mul, mul_one]
    · change algebraMap ℝ M (t : ℝ) * X.matrices =
        X.matrices * algebraMap ℝ M (t : ℝ)
      exact Algebra.commutes _ _
  rw [harrisAd_apply]
  change (a : g) * X * (↑a⁻¹ : g) = X
  rw [h.eq, Units.mul_inv_cancel_right]

private theorem harrisAd_factor (k : Gℝ) (X : g) :
    (harrisAd n I d k X).factor = X.factor := by
  rw [harrisAd_apply, ← map_inv]
  change ((1 : ℂ) * X.factor) * 1 = X.factor
  rw [one_mul, mul_one]

private theorem harrisUnitaryLieInclusion_injective : Function.Injective il := fun _ _ h =>
  HarrisUnitaryLieAlgebra.ext (congrArg HarrisLieAlgebra.matrices h)

variable (hn : 0 < n)

local notation "pk" => harrisKInfinityUnitaryProjection n I d hn

private theorem harrisUnitaryLieProjection_mem_kAlgebra (X : g) (hX : X ∈ (P).kAlgebra) :
    pl X ∈ (Q).kAlgebra := by
  change (X.matrices d - (X.factor / 2) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
    signatureMatrix n (n - 1) = signatureMatrix n (n - 1) *
      (X.matrices d - (X.factor / 2) • (1 : Matrix (Fin n) (Fin n) ℂ))
  change X.matrices d * signatureMatrix n (n - 1) =
    signatureMatrix n (n - 1) * X.matrices d at hX
  rw [sub_mul, mul_sub, hX, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

private theorem harrisUnitaryLieProjection_ad (k : K∞) (X : g) :
    pl ((P).ad k X) = (Q).ad (pk k) (pl X) := by
  apply harrisUnitaryLieInclusion_injective n I
  change il (pl (harrisAd n I d (k : Gℝ) X)) =
    il (HarrisUnitaryGroup.adjoint n I d (pk k).val (pl X))
  rw [harrisUnitaryLieInclusion_ad, harrisKInfinityUnitaryProjection_inclusion,
    map_mul (harrisAd n I d), ← map_inv (harrisSplitCentralScalar n I d),
    harrisAd_splitCentralScalar, one_mul]
  apply HarrisLieAlgebra.ext
  · rw [harrisAd_factor]
    rfl
  · let a : Mˣ := k.val.val.1
    change (harrisAd n I d (k : Gℝ) X).matrices -
        ((harrisAd n I d (k : Gℝ) X).factor / 2) • (1 : M) =
      (harrisAd n I d (k : Gℝ) (il (pl X))).matrices
    rw [harrisAd_factor, matrices_harrisAd, matrices_harrisAd]
    change (a : M) * X.matrices * (↑a⁻¹ : M) - (X.factor / 2) • (1 : M) =
      (a : M) * (X.matrices - (X.factor / 2) • (1 : M)) * (↑a⁻¹ : M)
    rw [← Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, ← Algebra.commutes (X.factor / 2) (a : M),
      mul_assoc (algebraMap ℂ M (X.factor / 2)), Units.mul_inv, mul_one]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (harrisUnitaryCompact n I d) V)
  (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Project the Harris pair onto the unitary pair for coefficients pulled back
along the compact and Lie projections. -/
def harrisCohomologyPullback : CohomologyPullback P Q (ρ.comp pk) (π.comp pl) ρ π where
  groupHom := pk
  lieHom := pl
  map_mem X := harrisUnitaryLieProjection_mem_kAlgebra n I d X
  map_ad := harrisUnitaryLieProjection_ad n I d hn
  group_action _ := rfl
  lie_action _ := rfl

private def harrisCohomologySection : CohomologyPullback Q P ρ π (ρ.comp pk) (π.comp pl) where
  groupHom := ik
  lieHom := il
  map_mem _ h := h
  map_ad k X := harrisUnitaryLieInclusion_ad n I d k.val X
  group_action k := congrArg ρ (harrisKInfinityUnitaryProjection_compactInclusion n I d hn k)
  lie_action X := congrArg π (harrisUnitaryLieProjection_inclusion n I X)

/-- A nonzero cohomology class of the unitary pair yields one for the similitude
pair in the same degree for the pulled-back coefficient actions. -/
theorem nontrivial_harrisCohomology_of_unitary (q : ℕ)
    (hq : Nontrivial (HarishChandraPair.cohomology (V := V) Q ρ π q)) :
    Nontrivial (HarishChandraPair.cohomology (V := V) P (ρ.comp pk) (π.comp pl) q) := by
  let f := harrisCohomologyPullback n I d hn ρ π
  have hi := f.cohomologyMap_injective_of_section (harrisCohomologySection n I d hn ρ π)
    (harrisUnitaryLieProjection_inclusion n I) q
  obtain ⟨x, y, hxy⟩ := hq.exists_pair_ne
  exact ⟨⟨f.cohomologyMap q x, f.cohomologyMap q y, fun h => hxy (hi h)⟩⟩

end Langlands.Shimura
