import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization
import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.KPLocalIntegralSplittingProof

/-! # Inverse spherical double cosets in dominant coordinates -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open GeneralLinear (permutation scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection sectionMap)
attribute [local instance] trivialCoefficientAction

/-- Changing the base point by conjugation inside the level preserves the
normalization of a central coset function. -/
theorem IsSphericalCosetFunction.conj_level {G C : Type*} [Group G] [Group C]
    {K : Subgroup G} {ζ : C →* G} {χ : C →* ℂˣ} {x k : G} {a : ℂ} {φ : G → ℂ}
    (h : IsSphericalCosetFunction K ζ χ (k⁻¹ * x * k) a φ)
    (hz : ∀ z g, Commute (ζ z) g) (hk : k ∈ K) : IsSphericalCosetFunction K ζ χ x a φ := by
  have he : x = k * (k⁻¹ * x * k) * ζ 1 * k⁻¹ := by rw [map_one]; group
  have hcell : x ∈ sphericalCell K ζ (k⁻¹ * x * k) := ⟨k, hk, k⁻¹, K.inv_mem hk, 1, he⟩
  have hx : φ x = a := by
    have ht := h.1 k hk k⁻¹ (K.inv_mem hk) 1
    rwa [← he, map_one, inv_one, Units.val_one, mul_one] at ht
  exact hx ▸ h.of_mem K χ hz hcell

variable {F : Type} [Field F] {r m n : ℕ}

/-- Dominant coordinate for inversion, obtained by reversing the inverse tuple. -/
def kpTraceDualTuple (a : Fin r → Fˣ) : Fin r → Fˣ := fun i => (a i.rev)⁻¹

theorem kpTraceDualTuple.pow (a : Fin r → Fˣ) (n : ℕ) :
    kpTraceDualTuple a ^ n = kpTraceDualTuple (a ^ n) := by
  funext i
  exact inv_pow (a i.rev) n

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

theorem kpTraceDualTuple.dominant {a : Fin r → Fˣ}
    (ha : Monotone fun i => absF (a i : F)) :
    Monotone fun i => absF (kpTraceDualTuple a i : F) := by
  intro i j hij
  simp only [kpTraceDualTuple, Units.val_inv_eq_inv_val, map_inv₀]
  simpa only [one_div] using one_div_le_one_div_of_le ((absF).pos_iff.2 (a j.rev).ne_zero)
    (ha (Fin.rev_le_rev.mpr hij))

theorem kpTraceDualTuple.modulus (a : Fin r → Fˣ) :
    kpDiagonalHalfModulus F (kpTraceDualTuple a) = kpDiagonalHalfModulus F a := by
  unfold kpDiagonalHalfModulus
  conv_rhs => rw [Finset.prod_comm]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
  refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
  change (if i < j then Real.sqrt (absF ((↑(a i.rev)⁻¹ : F) / ↑(a j.rev)⁻¹)) else 1) =
    if j.rev < i.rev then Real.sqrt (absF ((a j.rev : F) / a i.rev)) else 1
  simp only [Fin.rev_lt_rev, Units.val_inv_eq_inv_val, inv_div_inv]

theorem kpTraceDualTuple.modulus_pow (a : Fin r → Fˣ) (n : ℕ) :
    kpDiagonalHalfModulus F (kpTraceDualTuple a ^ n) = kpDiagonalHalfModulus F (a ^ n) := by
  rw [kpTraceDualTuple.pow, kpTraceDualTuple.modulus]

local notation "K" => GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)

theorem kpTraceDualTuple.linear {a : Fin r → Fˣ} {χ : Fˣ →* ℂˣ}
    {φ : GeneralLinear r F → ℂ} (hφ : IsSphericalCosetFunction K scalar χ
      (diagonalUnits (kpTraceDualTuple a)) (kpDiagonalHalfModulus F (kpTraceDualTuple a)) φ) :
    IsSphericalCosetFunction K scalar χ (diagonalUnits a)⁻¹ (kpDiagonalHalfModulus F a) φ := by
  let w := permutation r F Fin.revPerm
  have he : w⁻¹ * (diagonalUnits a)⁻¹ * w = diagonalUnits (kpTraceDualTuple a) := by
    rw [← map_inv]
    exact permutation_inv_mul_diagonalUnits_mul Fin.revPerm a⁻¹
  rw [← he, kpTraceDualTuple.modulus] at hφ
  exact hφ.conj_level (fun z g => Matrix.GeneralLinearGroup.scalar_commute z g)
    (permutation_mem_integralSubgroup _ _)

variable {σ : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}

theorem kpTraceDualTuple.cover (hD : D.base.toSubgroup =
    GeneralLinearGroup.integralSubgroup (Fin (m+1)) (FML.ringOfIntegers F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ a b : Fin (m+1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    {a : Fin (m+1) → Fˣ} {χ : Subgroup.center σ.Extension →* ℂˣ} {φ : σ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χ
      (sectionMap σ (diagonalUnits (kpTraceDualTuple a ^ n)))
      (kpDiagonalHalfModulus F (kpTraceDualTuple a ^ n)) φ) :
    IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χ
      (sectionMap σ (diagonalUnits (a ^ n)))⁻¹ (kpDiagonalHalfModulus F (a ^ n)) φ := by
  let w := permutation (m+1) F Fin.revPerm
  have hw : w ∈ D.base.toSubgroup := hD.symm ▸ permutation_mem_integralSubgroup _ _
  let g := D.lift ⟨w,hw⟩
  have hg : projection σ g = permutation (m+1) F Fin.revPerm := D.projects _
  let t := kpSphericalDiagonalLift H c hA hσ
  have he : g⁻¹ * (t a)⁻¹ * g = t (kpTraceDualTuple a) := by
    rw [← map_inv t]
    exact congrArg (fun z => z.val.val)
      (DFunLike.congr_fun (kpTorusPowerSection_weyl σ H c n hA hσ hg) a⁻¹)
  change IsSphericalCosetFunction _ _ _ (t (kpTraceDualTuple a)) _ _ at hφ
  rw [← he, kpTraceDualTuple.modulus_pow] at hφ
  exact hφ.conj_level (fun z x => (Subgroup.mem_center_iff.mp z.property x).symm) ⟨_,rfl⟩

end Langlands.KazhdanPatterson
