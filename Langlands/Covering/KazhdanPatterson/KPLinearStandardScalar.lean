import Langlands.Covering.KazhdanPatterson.KPLinearMinusculeSum
import Langlands.Representation.Unramified.PrincipalSeriesHecke
import Langlands.Representation.Unramified.TopHeckeOperator

/-! # The standard Satake scalars of the linear spherical model -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.IwasawaCartan Conductor
open Unramified Unramified.MinusculeCosets Multiplicative ValuativeRel Correspondence

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℕ} {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (χ : Fˣ →* ℂˣ) (hu : ∀ a : Fˣ, GeneralLinear.scalar a ∈
    integralSubgroup (FML.ringOfIntegers F) r → χ a = 1)

local notation "M" => linearSphericalModel hϖ χ hu
local notation "kF" => IsLocalRing.ResidueField (FML.ringOfIntegers F)

/-- The linear half modulus on a diagonal with uniformizers on the subset `S`. -/
def kpSubsetHalfModulus {m : ℕ} (q : ℝ) (S : Finset (Fin m)) : ℝ :=
  ∏ a : Fin m, ∏ b ∈ Finset.univ.filter (fun b => a < b),
    Real.sqrt (q ^ (-subsetExponent S a)) / Real.sqrt (q ^ (-subsetExponent S b))

theorem linear_latticeModulus_subset (S : Finset (Fin (r+1))) :
    ((M).latticeModulus (ofAdd (subsetExponent S)) : ℂ) =
      (kpSubsetHalfModulus (LocalField.residueCardinality F) S : ℂ) := by
  have ho := ord_eq_one_of_isUniformizingElement hϖ
  rw [(M).latticeModulus_eq_diagonal ho, show (M).n = 1 from rfl, pow_one,
    show (M).ϖ = ϖ from rfl]
  unfold kpDiagonalHalfModulus kpSubsetHalfModulus
  simp only [← Finset.prod_filter, uniformizerDiagonal, toAdd_ofAdd, map_div₀,
    Real.sqrt_div (AbsoluteValue.nonneg _ _)]
  simp only [abv_uniformizer_zpow ho]

theorem kpLatticeCharacter_subset (z : Fin (r+1) → ℂˣ) (S : Finset (Fin (r+1))) :
    (kpLatticeCharacter z (ofAdd (subsetExponent S)) : ℂ) = ∏ j ∈ S, (z j : ℂ) := by
  change ((∏ j, z j ^ subsetExponent S j : ℂˣ) : ℂ) = _
  simp [Units.coe_prod, subsetExponent, apply_ite]

variable {p : ℕ} [Fact p.Prime] (E : PadicField p)

/-- On noncentral generators, counting the residue parameters cancels the dependence
of the half modulus on the positions of the selected coordinates. -/
theorem kpLinearStandardValue_of_le
    (hq : LocalField.residueCardinality F = E.canonicalTopologicalData.residueCardinality)
    (z : Fin (r+1) → ℂˣ) (hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ)
    (i : Fin (r+2)) (hi : i.val ≤ r) :
    kpLinearStandardValue hϖ χ hu z i = standardHeckeScalar E (Eigenvalues.ofTuple z) i := by
  classical
  let : Fintype kF := Fintype.ofFinite _
  have hcard : Fintype.card kF = LocalField.residueCardinality F := Nat.card_eq_fintype_card.symm
  have hw : (kpLatticeCharacter z * (M).latticeModulus) (ofAdd 1) = χ ϖ := by
    rw [MonoidHom.mul_apply, (M).latticeModulus_one, mul_one, hz]
  simp only [kpLinearStandardValue, dite_eq_left hi]
  rw [linear_cartanSum_minuscule hϖ χ hu i hi _ hw, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  simp only [MonoidHom.mul_apply, Units.val_mul, kpLatticeCharacter_subset,
    linear_latticeModulus_subset, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    hcard, nsmul_eq_mul]
  rw [standardHeckeScalar, ← hq, elementaryCoefficient_ofTuple, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have key := radical_mul_sqrt_modulus _ (residueCardinality_pos (F := F)) S.1
  rw [S.2] at key
  have key' := congrArg (fun x : ℝ => (x : ℂ)) key
  unfold kpSubsetHalfModulus
  push_cast at key' ⊢
  rw [mul_comm (∏ j ∈ S.val, (z j : ℂ)), ← mul_assoc, key']

/-- The identity includes the last generator, whose value is fixed by the
central character compatibility. -/
theorem kpLinearStandardValue_eq
    (hq : LocalField.residueCardinality F = E.canonicalTopologicalData.residueCardinality)
    (z : Fin (r+1) → ℂˣ) (hz : kpLatticeCharacter z (ofAdd 1) = χ ϖ)
    (i : Fin (r+2)) :
    kpLinearStandardValue hϖ χ hu z i = standardHeckeScalar E (Eigenvalues.ofTuple z) i := by
  by_cases hi : i.val ≤ r
  · exact kpLinearStandardValue_of_le hϖ χ hu E hq z hz i hi
  simp only [kpLinearStandardValue, dite_eq_right hi, ← hz]
  rw [show i = Fin.last (r+1) by ext; simp; omega, standardHeckeScalar_last,
    elementaryCoefficient_ofTuple]
  have : Subsingleton {S : Finset (Fin (r+1)) // S.card = r+1} := by
    have he (S : {S : Finset (Fin (r+1)) // S.card = r+1}) : S.val = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (by simp [S.property])
    exact ⟨fun S T => Subtype.ext ((he S).trans (he T).symm)⟩
  rw [Fintype.sum_subsingleton _ ⟨Finset.univ, by simp⟩]
  simp [kpLatticeCharacter, Units.coe_prod]

end Langlands.KazhdanPatterson
