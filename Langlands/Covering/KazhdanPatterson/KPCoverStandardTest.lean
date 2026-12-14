import Langlands.Covering.KazhdanPatterson.KPSphericalTestParameter
import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization

/-! # The standard double cosets on the cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (sectionMap)
open MeasureTheory MeasureTheory.Measure Correspondence Langlands.Unramified
open Hecke.HeckeAlgebra.Corner (doubleCoset doubleCoset_mul_mul_of_mem_normalizer)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
  (μ : Measure σ.Extension) [μ.IsHaarMeasure] (K : OpenSubgroup σ.Extension)
  (hK : IsCompact (K : Set σ.Extension)) (ϖ : Fˣ)

/-- The diagonal tuple with the first `i` entries equal to the chosen field element. -/
def kpStandardTuple (r : ℕ) (ϖ : Fˣ) (i : Fin (r + 2)) : Fin (r + 1) → Fˣ :=
  fun j => if j.val < i.val then ϖ else 1

/-- The compact corner test with the ratio of half moduli dictated by
transfer of the normalized Cartan basis. -/
def kpCoverStandardTest (i : Fin (r + 2)) : Hecke.HeckeAlgebra.Corner μ K hK :=
  let a := kpStandardTuple r ϖ i
  ((kpDiagonalHalfModulus F (a ^ n) : ℂ) / (kpDiagonalHalfModulus F a : ℂ)) •
    doubleCoset K hK μ (sectionMap σ (diagonalUnits (a ^ n)))

local notation "f" => kpCoverStandardTest σ μ K hK ϖ

/-- Multiplying back by the linear half modulus gives the covering normalization. -/
theorem kpCoverStandardTest_normalization (i : Fin (r + 2)) :
    let a := kpStandardTuple r ϖ i
    (kpDiagonalHalfModulus F a : ℂ) • f i =
      (kpDiagonalHalfModulus F (a ^ n) : ℂ) •
        doubleCoset K hK μ (sectionMap σ (diagonalUnits (a ^ n))) := by
  dsimp only [kpCoverStandardTest]
  rw [smul_smul, mul_div_cancel₀ _ (kpDiagonalHalfModulus_ne_zero _)]

private theorem half_const (z : Fˣ) :
    kpDiagonalHalfModulus F (fun _ : Fin (r + 1) => z) = 1 := by
  simp [kpDiagonalHalfModulus]

theorem kpCoverStandardTest_zero : f 0 = 1 := by
  have he : kpStandardTuple r ϖ 0 = 1 := by ext; simp [kpStandardTuple]
  have h : kpDiagonalHalfModulus F (1 : Fin (r + 1) → Fˣ) = 1 := half_const 1
  simp only [kpCoverStandardTest, he, one_pow, h, Complex.ofReal_one, div_one, one_smul, map_one]
  exact Hecke.HeckeAlgebra.Corner.doubleCoset_one K hK μ

theorem kpCoverStandardTest_last : f (Fin.last (r + 1)) =
    doubleCoset K hK μ (scalarPowerLift σ n ϖ) := by
  have he : kpStandardTuple r ϖ (Fin.last (r + 1)) = fun _ => ϖ :=
    funext fun j => ite_eq_left j.isLt
  have hp : (fun _ : Fin (r + 1) => ϖ) ^ n = fun _ => ϖ ^ n := rfl
  simp only [kpCoverStandardTest, he, hp, half_const, Complex.ofReal_one, div_one, one_smul,
    diagonalUnits_const_eq_scalar, scalarPowerLift]

theorem kpCoverStandardTest_last_isUnit : IsUnit (f (Fin.last (r + 1))) := by
  rw [kpCoverStandardTest_last]
  let z := scalarPowerLift σ n ϖ
  have hz : z ∈ Subgroup.normalizer (K.toSubgroup : Set σ.Extension) :=
    Subgroup.center_le_normalizer _ (scalarPowerLift_mem_center σ n (fun a => Subtype.ext a.property) ϖ)
  let Y := doubleCoset K hK μ
  have hl : Y z * Y z⁻¹ = 1 := by
    simpa [Y] using doubleCoset_mul_mul_of_mem_normalizer K hK μ hz (Subgroup.inv_mem _ hz) 1
  have hr : Y z⁻¹ * Y z = 1 := by
    simpa [Y] using doubleCoset_mul_mul_of_mem_normalizer K hK μ (Subgroup.inv_mem _ hz) hz 1
  exact ⟨⟨Y z, Y z⁻¹, hl, hr⟩, rfl⟩

variable [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
  (ha : IsAdmissible ρ) (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)

local notation "χ" => kpSphericalCornerCharacter μ ρ ha K hK hd

/-- Encode the scalars of the normalized power double cosets in standard
coordinates for `E`. -/
def kpCoverStandardParameter : Eigenvalues (r + 1) :=
  kpSphericalTestParameter μ ρ ha K hK hd E f
    (by rw [kpCoverStandardTest_zero, map_one])
    ((kpCoverStandardTest_last_isUnit σ μ K hK ϖ).map χ).ne_zero

local notation "u" => kpCoverStandardParameter σ μ K hK ϖ ρ ha hd E

theorem kpCoverStandardParameter_spec (i : Fin (r + 2)) :
    standardHeckeScalar E u i = χ (f i) :=
  kpSphericalTestParameter_spec μ ρ ha K hK hd E f _ _ i

theorem kpCoverStandardParameter_letters [IsInvInvariant μ] (hu : IsUnitarizable ρ)
    (i : Fin (r + 2)) :
    ‖standardHeckeScalar E u i‖ ≤ (∫ g, ‖f i g‖ ∂μ) ∧
    ∀ (b : Bool) (x : fixedVectors ρ K.toSubgroup),
      Hecke.cornerAction μ ρ ha.1 K hK (if b then star (f i) else f i) x =
        (if b then starRingEnd ℂ (standardHeckeScalar E u i) else standardHeckeScalar E u i) • x :=
  kpSphericalTestParameter_letters μ ρ ha K hK hd E f _ _ hu i

end Langlands.KazhdanPatterson
