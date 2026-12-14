import Langlands.Covering.KazhdanPatterson.KPCoverStandardTest
import Langlands.Representation.Unramified.SphericalHeckeGenerationProof
import Langlands.Representation.Unramified.StandardHeckeSum
import Langlands.BaseChange.PadicCanonicalDataEquality
import Langlands.LocalField.CharZeroPadicRealization

/-! # Standard generators in the field model of the KP cover -/

noncomputable section
set_option quotPrecheck false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson

open MeasureTheory GeneralLinear GeneralLinear.Iwasawa Correspondence Langlands.Unramified
open Hecke.HeckeAlgebra.Corner

/-- The standard diagonal representatives together with the inverse of the
last, central representative. -/
def kpStandardDiagonals {F : Type} [Field F] (r : ℕ) (ϖ : Fˣ) : Set (GeneralLinear (r + 1) F) :=
  insert (scalar ϖ⁻¹) (Set.range fun i => diagonalUnits (kpStandardTuple r ϖ i))

theorem one_mem_kpStandardDiagonals {F : Type} [Field F] (r : ℕ) (ϖ : Fˣ) :
    1 ∈ kpStandardDiagonals r ϖ := by
  refine Set.mem_insert_of_mem _ ⟨0, ?_⟩
  dsimp only
  rw [show kpStandardTuple r ϖ 0 = 1 by ext; simp [kpStandardTuple]]
  exact map_one diagonalUnits

section Padic

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p) (r : ℕ)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

local notation "ϖ" => F.canonicalTopologicalData.uniformizerUnit
local notation "K" => sphericalOpenSubgroup F r
local notation "hc" => sphericalOpenSubgroup_isCompact F r
local notation "μ" => sphericalHaar F r
local notation "D" => doubleCoset K hc μ

private theorem padic_generation (g : GeneralLinear (r + 1) F.Carrier) :
    D g ∈ Algebra.adjoin ℂ (D '' kpStandardDiagonals r ϖ) := by
  let A := Algebra.adjoin ℂ (D '' kpStandardDiagonals r ϖ)
  have hle : Algebra.adjoin ℂ (Set.range (standardHeckeElement F r)) ≤ A := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨standardDiagonal F r i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩
  let z := standardDiagonal F r (Fin.last (r + 1))
  have hz : z ∈ Subgroup.normalizer ((K).toSubgroup : Set (GeneralLinear (r + 1) F.Carrier)) :=
    Subgroup.center_le_normalizer _ (SphericalGeneration.standardDiagonal_last_mem_center F r)
  have he : z⁻¹ = scalar ϖ⁻¹ := by
    unfold z
    rw [SphericalGeneration.standardDiagonal_last, diagonalUnits_const_eq_scalar, map_inv]
  have hmem : D z⁻¹ ∈ A := Algebra.subset_adjoin ⟨z⁻¹, he.symm ▸ Set.mem_insert _ _, rfl⟩
  have hi : D z⁻¹ * D z = 1 := by
    simpa using doubleCoset_mul_mul_of_mem_normalizer K hc μ (Subgroup.inv_mem _ hz) hz 1
  obtain ⟨m, hm⟩ := sphericalHeckeGeneration p F r (D g)
  have hcanc (k : ℕ) : D z⁻¹ ^ k * D z ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ' (D z), mul_assoc, ← mul_assoc (D z⁻¹), hi, one_mul, ih]
  have ht := A.mul_mem (A.pow_mem hmem m) (hle hm)
  change D z⁻¹ ^ m * (D z ^ m * D g) ∈ A at ht
  rwa [← mul_assoc, hcanc, one_mul] at ht

end Padic

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Generation of the compact corner on the original field, for a choice
of uniformizer, hyperspecial level and Haar measure. -/
def HasKPStandardGenerators (r : ℕ) (ϖ : Fˣ) : Prop :=
  let G := GeneralLinear (r + 1) F
  haveI := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  letI : MeasurableSpace G := borel _
  haveI : BorelSpace G := ⟨rfl⟩
  ∃ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (μ : Measure G) (_ : μ.IsHaarMeasure),
    K.toSubgroup = GeneralLinearGroup.integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F) ∧
    ∀ g, doubleCoset K hK μ g ∈ Algebra.adjoin ℂ (doubleCoset K hK μ '' kpStandardDiagonals r ϖ)

private theorem of_padic_data {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p)
    (T : E.TopologicalData) (r : ℕ) :
    letI := T.topology
    letI := T.valuativeRel
    haveI := T.localField
    IsUniformizingElement (ValuativeRel.valuation E.Carrier) T.uniformizerUnit ∧
    HasKPStandardGenerators E.Carrier r T.uniformizerUnit := by
  rw [T.eq_of_same_padicField E.canonicalTopologicalData]
  refine ⟨uniformizerUnit_isUniformizingElement E, sphericalOpenSubgroup E r,
    sphericalOpenSubgroup_isCompact E r, sphericalHaar E r, inferInstance, ?_, padic_generation E r⟩
  exact integralSubgroup_eq_entrywise _

theorem exists_kpStandardGenerators [CharZero F] (r : ℕ) :
    ∃ ϖ : Fˣ, IsUniformizingElement (ValuativeRel.valuation F) ϖ ∧ HasKPStandardGenerators F r ϖ :=
  ⟨_, of_padic_data (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F) r⟩

end Langlands.KazhdanPatterson
