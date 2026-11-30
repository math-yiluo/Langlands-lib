import Langlands.BushnellKutzko.BetaExtensionStatement
import Langlands.BushnellKutzko.BetaExtensionScalar
import Langlands.BushnellKutzko.BetaExtensionDeterminant
import Langlands.BushnellKutzko.HeisenbergIntertwiningDimensionStatement
import Langlands.BushnellKutzko.IntertwiningIntersection
import Langlands.BushnellKutzko.IntertwinedResidueDeterminantProof
import Langlands.BushnellKutzko.NormalizerProof
import Langlands.BushnellKutzko.RelativeUnitDoubleCosetProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.SimpleStratumUnitGroups

/-! # Reduction of beta-extension existence and classification -/

noncomputable section

open ValuativeRel Representation
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW uW₁ uW₂

section Inputs

/-- The nonscalar existence clause of BK93 (5.2.2)(i). -/
def BetaExtensionNonscalarExistenceStatement : Prop :=
  ∀ (F : Type uF) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (V : Type uV) [AddCommGroup V] [Module F V]
    (ψF : AddChar F ℂ), IsBKAdditiveCharacter ψF →
    ∀ (S : Stratum 𝒪[F] F V), S.r = 0 → S.IsSimple → elementAlgebra S.b ≠ ⊥ →
    ∀ q : S.DefiningSequenceChoice, ∀ θ ∈ simpleCharacters ψF S.chain S.n S.b q.tail 0,
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (η : Representation ℂ (simpleJGroup S.chain S.n S.b q.tail 1) W),
      IsHeisenbergRepresentation S.chain S.n S.b q.tail θ η →
      ∃ (d : ℕ) (κ : Representation ℂ (simpleJ S.chain S.n S.b q.tail) (Fin d → ℂ)),
        IsBetaExtension S.chain S.n S.b q.tail η κ

end Inputs

section StratumGroups

variable {F : Type uF} [Field F] [ValuativeRel F]
  {V : Type uV} [AddCommGroup V] [Module F V]

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (S : Stratum 𝒪[F] F V) (q : S.DefiningSequenceChoice)

local notation "G" => (Module.End F V)ˣ
local notation "J" => simpleJ S.chain S.n S.b q.tail
local notation "J₁" => simpleJGroup S.chain S.n S.b q.tail 1
local notation "Bβ" => centralizerUnitGroup S.b
local notation "U" => relativeUnitFiltration S.chain S.b 0

/-- Normality of `J^1` in `J` follows from the literal group intersections. -/
theorem simpleJGroup_one_normal_of_group_properties
    (hGroups : SimpleStratumGroupPropertiesStatement.{uF, uV})
    (hr : S.r = 0) (hS : S.IsSimple) : Subgroup.Normal (Subgroup.subgroupOf J₁ J) := by
  have hcar := (hGroups F V S hr hS q).1
  have hmem (x : G) : x ∈ J₁ ↔ x ∈ J ∧ x ∈ S.chain.unitFiltration 1 := by
    change x ∈ (J₁ : Set G) ↔ x ∈ (J : Set G) ∧ x ∈ S.chain.unitFiltration 1
    rw [(hcar 1).2, (hcar 0).2]
    change (_ ∧ _) ↔ (_ ∧ _) ∧ _
    refine ⟨fun h => ⟨⟨S.chain.unitFiltration_antitone (Nat.zero_le 1) h.1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer
    (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail)).mpr
  intro g hg
  have hnorm := normalizer F V S.chain
  have hstab : g ∈ S.chain.stabilizer :=
    (hnorm.1 0).1 (simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 0 hg)
  have hunit : g ∈ Subgroup.normalizer (S.chain.unitFiltration 1 : Set G) :=
    (hnorm.2.2.1 1).symm ▸ hstab
  rw [Subgroup.mem_normalizer_iff]
  intro x
  rw [hmem, hmem]
  exact and_congr
    ((Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (H := J) hg)) x)
    ((Subgroup.mem_normalizer_iff.mp hunit) x)

/-- A determinant character of the relative units, trivial on `J^1` after
inflation to `J`, intertwines on the entire `J` intersection. -/
theorem character_intertwines_of_det_of_group_properties
    (hGroups : SimpleStratumGroupPropertiesStatement.{uF, uV})
    (hr : S.r = 0) (hS : S.IsSimple)
    (ξ : J →* ℂˣ) (htriv : ∀ j : J, (j : G) ∈ J₁ → ξ j = 1)
    (hξ : BetaExtensionDeterminantCondition S hS q ξ) :
    ∀ y ∈ Bβ, y ∈ characterSelfIntertwining ξ := by
  intro y hy
  apply characterSelfIntertwining_of_factors
    (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
    (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail) ξ htriv
    (relativeUnit_character_intertwines_of_det S hS q ξ hξ y hy)
  intro x hx hyx
  refine exists_factors_on_conjugate_intersection (B := Bβ) (L := S.chain.unitFiltration 1)
    inf_le_left (simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 1)
    (inf_le_inf le_rfl (S.chain.unitFiltration_antitone (Nat.zero_le 1)))
    (relativeUnitFiltration_one_le_simpleJGroup_one S.chain S.n S.b q.tail)
    (simpleJ_factors_of_group_properties S q hGroups hr hS) hy ?_ hx hyx
  intro z hzB hz
  have he := relativeUnitDoubleCoset F V S.chain S.b hS.1.1.fst hS.1.1.snd 1 le_rfl y hy
  exact he ▸ ⟨hz, hzB⟩

end StratumGroups

/-- The exact existence and classification proposition follows from nonscalar
existence, the stratum group properties and the Heisenberg dimension formula. -/
theorem betaExtension_of_structural_inputs
    (hGroups : SimpleStratumGroupPropertiesStatement.{uF, uV})
    (hDimension : HeisenbergIntertwiningDimensionStatement.{uF, uV, uW})
    (hExist : BetaExtensionNonscalarExistenceStatement.{uF, uV, uW}) :
    BetaExtensionStatement.{uF, uV, uW, uW₁, uW₂} := by
  classical
  intro F _ _ _ _ V _ _ ψF hψ S hr hS q θ hθ W _ _ η hη
  refine ⟨?_, ?_⟩
  · by_cases hβ : elementAlgebra S.b = ⊥
    · exact betaExtension_exists_of_scalar ψF hψ S hr hS hβ q θ hθ η hη
    · exact hExist F V ψF hψ S hr hS hβ q θ hθ W η hη
  · intro W₁ _ _ κ hκ W₂ _ _ _ κ' hκ's _
    have hN := simpleJGroup_one_normal_of_group_properties S q hGroups hr hS
    have hR (y : (Module.End F V)ˣ) (hy : y ∈ centralizerUnitGroup S.b) :
        Module.finrank ℂ (intertwiningSpace η η y) = 1 := by
      let J₁ : Set (Module.End F V)ˣ := simpleJGroup S.chain S.n S.b q.tail 1
      have hyJ : y ∈ J₁ * (centralizerUnitGroup S.b : Set (Module.End F V)ˣ) * J₁ := by
        have h1 : 1 ∈ J₁ := Subgroup.one_mem _
        simpa only [one_mul, mul_one] using Set.mul_mem_mul (Set.mul_mem_mul h1 hy) h1
      have h := hDimension F V ψF hψ S hr hS q θ hθ W η hη y
      exact h.trans (ite_eq_left hyJ)
    have hCompare := betaExtension_iff_intertwined_character_twist η hη.2.2.1 hN hR κ hκ κ' hκ's
    constructor
    · intro hκ'
      obtain ⟨ξ, htriv, hξ, et⟩ := hCompare.mp hκ'
      exact ⟨ξ, htriv, determinantCondition_of_centralizerIntertwining
        intertwinedResidueDeterminant S hS q ξ htriv hξ, et⟩
    · rintro ⟨ξ, htriv, hχ, et⟩
      exact hCompare.mpr ⟨ξ, htriv,
        character_intertwines_of_det_of_group_properties S q hGroups hr hS ξ htriv hχ, et⟩

/-- With the stratum group properties supplied by `simpleStratumGroupProperties`,
the beta-extension theorem follows from the Heisenberg intertwining dimension and
nonscalar existence. -/
theorem betaExtension_of_dimension_and_nonscalar
    (hDimension : HeisenbergIntertwiningDimensionStatement.{uF, uV, uW})
    (hExist : BetaExtensionNonscalarExistenceStatement.{uF, uV, uW}) :
    BetaExtensionStatement.{uF, uV, uW, uW₁, uW₂} :=
  betaExtension_of_structural_inputs simpleStratumGroupProperties hDimension hExist

end Langlands.BushnellKutzko
