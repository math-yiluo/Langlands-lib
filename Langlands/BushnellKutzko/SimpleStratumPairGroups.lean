import Langlands.BushnellKutzko.SimpleDimensionGroups
import Langlands.BushnellKutzko.NormalizerProof
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof
import Langlands.BushnellKutzko.HeisenbergCharacterLocalData
import Langlands.BushnellKutzko.LatticeChainUnitComparison

/-! # Unit groups attached to two lattice chains -/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uΓ uF uV

section GroupIndex

variable {Γ : Type uΓ} [Group Γ]

/-- If `U` normalizes `J`, then `[U ⊔ J : J] = [U : U ∩ J]`. -/
theorem relIndex_sup_of_le_normalizer {U J : Subgroup Γ}
    (hU : U ≤ Subgroup.normalizer (J : Set Γ)) :
    J.relIndex (U ⊔ J) = J.relIndex U := by
  have hJN : J ≤ Subgroup.normalizer (J : Set Γ) := Subgroup.le_normalizer
  have h := Subgroup.relIndex_sup_right (H := U.subgroupOf (Subgroup.normalizer (J : Set Γ)))
    (K := J.subgroupOf (Subgroup.normalizer (J : Set Γ)))
  rw [← Subgroup.subgroupOf_sup hU hJN, Subgroup.relIndex_subgroupOf (sup_le hU hJN),
    Subgroup.relIndex_subgroupOf hU] at h
  exact h

/-- The generalized group index may be computed in a common supergroup in which both groups
have finite index. -/
theorem groupIndexRatio_eq_of_ge {K₁ K₂ Z : Subgroup Γ} (h₁ : K₁ ≤ Z) (h₂ : K₂ ≤ Z)
    (hf₁ : K₁.relIndex Z ≠ 0) (hf₂ : K₂.relIndex Z ≠ 0) :
    groupIndexRatio K₁ K₂ = (K₂.relIndex Z : ℚ) / (K₁.relIndex Z : ℚ) := by
  have hD : (K₁ ⊓ K₂).relIndex Z ≠ 0 := Subgroup.relIndex_inf_ne_zero hf₁ hf₂
  have e₁ := Subgroup.relIndex_mul_relIndex (K₁ ⊓ K₂) K₁ Z inf_le_left h₁
  have e₂ := Subgroup.relIndex_mul_relIndex (K₁ ⊓ K₂) K₂ Z inf_le_right h₂
  rw [Subgroup.inf_relIndex_left] at e₁
  rw [Subgroup.inf_relIndex_right] at e₂
  have hq₁ : (K₁.relIndex Z : ℚ) ≠ 0 := by exact_mod_cast hf₁
  have h21 : K₁.relIndex K₂ ≠ 0 := fun h => hD (by rw [← e₂, h, zero_mul])
  have hq₂ : (K₁.relIndex K₂ : ℚ) ≠ 0 := by exact_mod_cast h21
  rw [groupIndexRatio, div_eq_div_iff hq₂ hq₁]
  have h : (K₂.relIndex K₁ : ℚ) * K₁.relIndex Z = K₁.relIndex K₂ * K₂.relIndex Z := by
    exact_mod_cast e₁.trans e₂.symm
  rw [h, mul_comm]

/-- The index comparison of BK93 (5.1.17). Let `J₁` and `J₂` have finite index in `Γ`,
and let `U₂ ≤ Γ` normalize `J₁`, with `J₁ ∩ U₂ = U₁`. If `d₁ (U₁ : U₂) = d₂ (J₁ : J₂)`,
then `[Γ : J₂] d₂ = [Γ : U₂ J₁] d₁` and `[Γ : U₂ J₁]` is finite. -/
theorem relIndex_mul_eq_of_groupIndexRatio {Γ' J₁ J₂ U₁ U₂ : Subgroup Γ} (hJ₁Γ : J₁ ≤ Γ')
    (hJ₂Γ : J₂ ≤ Γ') (hU₂Γ : U₂ ≤ Γ') (hU₁₂ : U₁ ≤ U₂)
    (hnorm : U₂ ≤ Subgroup.normalizer (J₁ : Set Γ)) (hinf : J₁ ⊓ U₂ = U₁)
    (hfJ₁ : J₁.relIndex Γ' ≠ 0) (hfJ₂ : J₂.relIndex Γ' ≠ 0) {d₁ d₂ : ℕ}
    (h : (d₁ : ℚ) * groupIndexRatio U₁ U₂ = d₂ * groupIndexRatio J₁ J₂) :
    J₂.relIndex Γ' * d₂ = (U₂ ⊔ J₁).relIndex Γ' * d₁ ∧ (U₂ ⊔ J₁).relIndex Γ' ≠ 0 := by
  have hAΓ : U₂ ⊔ J₁ ≤ Γ' := sup_le hU₂Γ hJ₁Γ
  have hmul := Subgroup.relIndex_mul_relIndex J₁ (U₂ ⊔ J₁) Γ' le_sup_right hAΓ
  have hsup : J₁.relIndex (U₂ ⊔ J₁) = U₁.relIndex U₂ := by
    rw [relIndex_sup_of_le_normalizer hnorm, ← Subgroup.inf_relIndex_right, hinf]
  rw [hsup] at hmul
  have hr : U₁.relIndex U₂ ≠ 0 := fun h0 => hfJ₁ (by rw [← hmul, h0, zero_mul])
  have hA0 : (U₂ ⊔ J₁).relIndex Γ' ≠ 0 := fun h0 => hfJ₁ (by rw [← hmul, h0, mul_zero])
  refine ⟨?_, hA0⟩
  rw [groupIndexRatio_eq_of_ge hJ₁Γ hJ₂Γ hfJ₁ hfJ₂, groupIndexRatio,
    Subgroup.relIndex_eq_one.mpr hU₁₂, ← hmul] at h
  have hrq : (U₁.relIndex U₂ : ℚ) ≠ 0 := by exact_mod_cast hr
  have hAq : ((U₂ ⊔ J₁).relIndex Γ' : ℚ) ≠ 0 := by exact_mod_cast hA0
  have key : ((J₂.relIndex Γ' * d₂ : ℕ) : ℚ) = ((U₂ ⊔ J₁).relIndex Γ' * d₁ : ℕ) := by
    push_cast at h ⊢
    field_simp at h
    linear_combination -h
  exact_mod_cast key

end GroupIndex

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An inclusion of orders gives an inclusion of their unit groups. -/
theorem LatticeChain.unitFiltration_zero_le_of_order_le {L₁ L₂ : LatticeChain 𝒪[F] F V}
    (h : L₁.endFiltration 0 ≤ L₂.endFiltration 0) :
    L₁.unitFiltration 0 ≤ L₂.unitFiltration 0 := by
  intro g hg
  obtain ⟨h1, h2, -⟩ := hg
  have h1' : (g : A) ∈ L₂.endFiltration 0 := h (L₁.mem_order_iff_mem_endFiltration.mp h1)
  have h2' : ((g⁻¹ : G) : A) ∈ L₂.endFiltration 0 := h (L₁.mem_order_iff_mem_endFiltration.mp h2)
  refine ⟨L₂.mem_order_iff_mem_endFiltration.mpr h1', L₂.mem_order_iff_mem_endFiltration.mpr h2',
    ?_⟩
  exact sub_mem h1' (L₂.mem_order_iff_mem_endFiltration.mp (one_mem _))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Relative units at depth one lie in the corresponding stratum group. -/
theorem relativeUnitFiltration_one_le_simpleJGroup_one
    (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A) :
    relativeUnitFiltration L β 1 ≤ simpleJGroup L n β tail 1 := by
  intro g hg
  apply Subgroup.subset_closure
  refine ⟨hg.2, ?_⟩
  have hc : (g : A) ∈ centralizerLattice L β 0 := by
    refine ⟨L.mem_order_iff_mem_endFiltration.mp hg.2.1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have h : β * (g : A) = (g : A) * β := hg.1
    simp [adjointMap, h]
  cases tail <;> exact Submodule.mem_sup_left hc

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `J¹(β, 𝔄)` meets the centralizer of `β` in `U¹(𝔅_β)`. -/
theorem simpleJGroup_one_inf_centralizerUnitGroup (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A) :
    simpleJGroup L n β tail 1 ⊓ centralizerUnitGroup β = relativeUnitFiltration L β 1 := by
  apply le_antisymm
  · rintro g ⟨hJ, hc⟩
    exact ⟨hc, simpleJGroup_le_unitFiltration L n β tail 1 hJ⟩
  · intro g hg
    exact ⟨relativeUnitFiltration_one_le_simpleJGroup_one L n β tail hg, hg.1⟩

/-- The units of an order contained in the order of a second chain normalize the level-one
groups of a simple stratum on the second chain. -/
theorem relativeUnitFiltration_le_normalizer_simpleJGroup {L₁ L₂ : LatticeChain 𝒪[F] F V}
    (h : L₂.endFiltration 0 ≤ L₁.endFiltration 0) (n : ℤ) (β : A) (tail : List A)
    (hK : relativeOrderNormalizer L₁ β ≤
      Subgroup.normalizer (simpleJGroup L₁ n β tail 1 : Set G)) (m : ℕ) :
    relativeUnitFiltration L₂ β m ≤ Subgroup.normalizer (simpleJGroup L₁ n β tail 1 : Set G) := by
  intro g hg
  apply hK
  refine ⟨hg.1, (normalizer F V L₁).1 0 |>.1 ?_⟩
  exact LatticeChain.unitFiltration_zero_le_of_order_le h
    (L₂.unitFiltration_antitone (Nat.zero_le m) hg.2)

/-- The degree identity of BK93 (5.1.17). Let `[𝔄ᵢ, nᵢ, 0, β]` be simple strata with the same
element, with `𝔄₂ ⊆ 𝔄₁` and `𝔓₁ ⊆ 𝔓₂`, and let `dᵢ² = (J¹ᵢ : H¹ᵢ)`. Then
`[U¹(𝔄₂) : J¹₂] d₂ = [U¹(𝔄₂) : U¹(𝔅₂) J¹₁] d₁`, and both indices are finite. -/
theorem relIndex_simpleJGroup_mul_dimension_eq (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b)
    (hr₁ : S₁.r = 0) (hr₂ : S₂.r = 0) (hs₁ : S₁.IsSimple) (hs₂ : S₂.IsSimple)
    (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice)
    (hA : S₂.chain.endFiltration 0 ≤ S₁.chain.endFiltration 0)
    (hP : S₁.chain.endFiltration 1 ≤ S₂.chain.endFiltration 1) {d₁ d₂ : ℕ}
    (hd₁ : d₁ ^ 2 = (simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
      (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1))
    (hd₂ : d₂ ^ 2 = (simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex
      (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1)) :
    (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex (S₂.chain.unitFiltration 1) * d₂ =
      (relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
        (S₂.chain.unitFiltration 1) * d₁ ∧
    (relativeUnitFiltration S₂.chain S₁.b 1 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
        (S₂.chain.unitFiltration 1) ≠ 0 ∧
    (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex (S₂.chain.unitFiltration 1) ≠ 0 := by
  have hc₁ := (simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).1 1
  have hc₂ := (simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1
  have hK₁ := ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).2.2.1 1).2
  have hΓ : S₁.chain.unitFiltration 1 ≤ S₂.chain.unitFiltration 1 :=
    LatticeChain.unitFiltration_le_of_endFiltration_le S₂.chain S₁.chain le_rfl hP
  have hJ₁Γ := (simpleJGroup_le_unitFiltration S₁.chain S₁.n S₁.b q₁.tail 1).trans hΓ
  have hJ₂Γ := simpleJGroup_le_unitFiltration S₂.chain S₂.n S₂.b q₂.tail 1
  have hU₁₂ : relativeUnitFiltration S₁.chain S₁.b 1 ≤ relativeUnitFiltration S₂.chain S₁.b 1 :=
    fun g hg => ⟨hg.1, hΓ hg.2⟩
  have hnorm := relativeUnitFiltration_le_normalizer_simpleJGroup hA S₁.n S₁.b q₁.tail hK₁ 1
  have hinf : simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 ⊓ relativeUnitFiltration S₂.chain S₁.b 1 =
      relativeUnitFiltration S₁.chain S₁.b 1 := by
    apply le_antisymm
    · rintro g ⟨hJ, hc, -⟩
      rw [← simpleJGroup_one_inf_centralizerUnitGroup S₁.chain S₁.n S₁.b q₁.tail]
      exact ⟨hJ, hc⟩
    · intro g hg
      exact ⟨relativeUnitFiltration_one_le_simpleJGroup_one _ _ _ _ hg, hU₁₂ hg⟩
  obtain ⟨m₁, hm₁, -, hmJ₁⟩ := exists_unitFiltration_le_simpleGroups S₁.chain S₁.n S₁.b q₁.tail
    hc₁.1 hc₁.2
  obtain ⟨m₂, hm₂, -, hmJ₂⟩ := exists_unitFiltration_le_simpleGroups S₂.chain S₂.n S₂.b q₂.tail
    hc₂.1 hc₂.2
  obtain ⟨m₃, hm₃, h₃⟩ := LatticeChain.exists_unitFiltration_le S₁.chain S₂.chain hm₁
  have hfJ₁ : (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
      (S₂.chain.unitFiltration 1) ≠ 0 := fun h =>
    S₂.chain.unitFiltration_relIndex_one_ne_zero hm₃
      (Subgroup.relIndex_eq_zero_of_le_left (h₃.trans hmJ₁) h)
  have hfJ₂ : (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex
      (S₂.chain.unitFiltration 1) ≠ 0 := fun h =>
    S₂.chain.unitFiltration_relIndex_one_ne_zero hm₂ (Subgroup.relIndex_eq_zero_of_le_left hmJ₂ h)
  have hG1 := dimension_mul_groupIndexRatio_eq simpleStratumGroupProperties S₁ S₂ hb hr₁ hr₂ hs₁
    hs₂ q₁ q₂ hd₁ hd₂
  have hU2b : relativeUnitFiltration S₂.chain S₂.b 1 = relativeUnitFiltration S₂.chain S₁.b 1 := by
    rw [hb]
  rw [hU2b] at hG1
  obtain ⟨h1, h2⟩ := relIndex_mul_eq_of_groupIndexRatio hJ₁Γ hJ₂Γ inf_le_right hU₁₂ hnorm hinf
    hfJ₁ hfJ₂ hG1
  exact ⟨h1, h2, hfJ₂⟩

end Langlands.BushnellKutzko
