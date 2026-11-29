import Langlands.BushnellKutzko.LatticeRefinementBounds
import Langlands.BushnellKutzko.SimpleStratumPairGroups

/-! # Indices for inducing from `J(β, 𝔄₂)` and `U(𝔅₂) J¹(β, 𝔄₁)` (BK93 (5.2.5)) -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

set_option maxHeartbeats 2000000 in
/-- **The degree identity of BK93 (5.2.5).** Let `[𝔄ᵢ, nᵢ, 0, β]` be simple strata with the same
element, every lattice of the chain of `𝔄₁` being a lattice of the chain of `𝔄₂`, and let
`dᵢ² = (J¹ᵢ : H¹ᵢ)`. In `Γ = U(𝔅₂) U¹(𝔄₂)`,
`[Γ : U(𝔅₂) J¹₁] d₁ = [Γ : J₂] d₂`, and both indices are finite. -/
theorem relIndex_nestedInduction_mul_dimension_eq (S₁ S₂ : Stratum 𝒪[F] F V)
    (hb : S₂.b = S₁.b) (hr₁ : S₁.r = 0) (hr₂ : S₂.r = 0) (hs₁ : S₁.IsSimple)
    (hs₂ : S₂.IsSimple) (q₁ : S₁.DefiningSequenceChoice) (q₂ : S₂.DefiningSequenceChoice)
    (href : ∀ i, ∃ j, S₂.chain.lattice j = S₁.chain.lattice i) {d₁ d₂ : ℕ}
    (hd₁ : d₁ ^ 2 = (simpleHGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
      (simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1))
    (hd₂ : d₂ ^ 2 = (simpleHGroup S₂.chain S₂.n S₂.b q₂.tail 1).relIndex
      (simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1)) :
    (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
        (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1) * d₁ =
      (simpleJ S₂.chain S₂.n S₂.b q₂.tail).relIndex
        (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1) * d₂ ∧
    (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1).relIndex
        (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1) ≠ 0 ∧
    (simpleJ S₂.chain S₂.n S₂.b q₂.tail).relIndex
        (relativeUnitFiltration S₂.chain S₁.b 0 ⊔ S₂.chain.unitFiltration 1) ≠ 0 := by
  classical
  let β := S₁.b
  let U0₂ := relativeUnitFiltration S₂.chain β 0
  let U1₂ := relativeUnitFiltration S₂.chain β 1
  let U1₁ := relativeUnitFiltration S₁.chain β 1
  let Γ₁ := S₂.chain.unitFiltration 1
  let J1₁ := simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1
  let J1₂ := simpleJGroup S₂.chain S₂.n S₂.b q₂.tail 1
  let J₂ := simpleJ S₂.chain S₂.n S₂.b q₂.tail
  let P := U0₂ ⊔ J1₁
  let Q := U1₂ ⊔ J1₁
  let Γ := U0₂ ⊔ Γ₁
  have hA : S₂.chain.endFiltration 0 ≤ S₁.chain.endFiltration 0 := fun x hx =>
    S₁.chain.mem_order_iff_mem_endFiltration.1
      ((LatticeChain.refinement_order_endFiltration_bounds href).1
        (S₂.chain.mem_order_iff_mem_endFiltration.2 hx))
  have hP : S₁.chain.endFiltration 1 ≤ S₂.chain.endFiltration 1 :=
    (LatticeChain.refinement_order_endFiltration_bounds href).2
  obtain ⟨hdeg, hQfin, -⟩ := relIndex_simpleJGroup_mul_dimension_eq S₁ S₂ hb hr₁ hr₂ hs₁ hs₂
    q₁ q₂ hA hP hd₁ hd₂
  change J1₂.relIndex Γ₁ * d₂ = Q.relIndex Γ₁ * d₁ at hdeg
  change Q.relIndex Γ₁ ≠ 0 at hQfin
  have hΓ₁ : S₁.chain.unitFiltration 1 ≤ Γ₁ :=
    LatticeChain.unitFiltration_le_of_endFiltration_le S₂.chain S₁.chain le_rfl hP
  have hJ₁Γ₁ : J1₁ ≤ Γ₁ := (simpleJGroup_le_unitFiltration S₁.chain S₁.n S₁.b q₁.tail 1).trans hΓ₁
  have hJ1₂Γ₁ : J1₂ ≤ Γ₁ := simpleJGroup_le_unitFiltration S₂.chain S₂.n S₂.b q₂.tail 1
  have hU12 : U1₂ ≤ U0₂ := fun g hg => ⟨hg.1, S₂.chain.unitFiltration_antitone (Nat.zero_le 1) hg.2⟩
  have hU0₂ : U0₂ ≤ S₂.chain.unitFiltration 0 := inf_le_right
  have hQP : Q ≤ P := sup_le_sup_right hU12 _
  have hPΓ : P ≤ Γ := sup_le le_sup_left (hJ₁Γ₁.trans le_sup_right)
  have hQΓ₁ : Q ≤ Γ₁ := sup_le inf_le_right hJ₁Γ₁
  have hΓ₁Γ : Γ₁ ≤ Γ := le_sup_right
  -- the structure of `J₂`
  have hK₁ := ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).2.2.1 1).2
  have hK₂ := ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).2.2.1 1).2
  have hU0b : relativeUnitFiltration S₂.chain S₂.b 0 = U0₂ := by
    change relativeUnitFiltration S₂.chain S₂.b 0 = relativeUnitFiltration S₂.chain S₁.b 0
    rw [hb]
  have hU1b : relativeUnitFiltration S₂.chain S₂.b 1 = U1₂ := by
    change relativeUnitFiltration S₂.chain S₂.b 1 = relativeUnitFiltration S₂.chain S₁.b 1
    rw [hb]
  have hJ₂ : J₂ = U0₂ ⊔ J1₂ := by
    rw [← hU0b]
    exact simpleJ_eq_relativeUnitFiltration_sup S₂ hr₂ hs₂ q₂
  have hJ1₂J₂ : J1₂ ≤ J₂ := simpleJGroup_one_le_simpleJ S₂.chain S₂.n S₂.b q₂.tail
  have hJ₂Γ : J₂ ≤ Γ := by
    rw [hJ₂]
    exact sup_le le_sup_left (hJ1₂Γ₁.trans le_sup_right)
  -- `c = [U(𝔅₂) : U¹(𝔅₂)]`
  have hinfU : Γ₁ ⊓ U0₂ = U1₂ := by
    apply le_antisymm
    · rintro g ⟨h1, hc, -⟩
      exact ⟨hc, h1⟩
    · intro g hg
      exact ⟨hg.2, hU12 hg⟩
  have hc0 : U1₂.relIndex U0₂ ≠ 0 := by
    rw [← hinfU, Subgroup.inf_relIndex_right]
    intro h
    exact (S₂.chain.unitFiltration_one_finiteIndex_in_zero).index_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_right hU0₂ h)
  -- `[Γ : Γ₁] = c`
  have hΓΓ₁ : Γ₁.relIndex Γ = U1₂.relIndex U0₂ := by
    show Γ₁.relIndex (U0₂ ⊔ Γ₁) = _
    rw [relIndex_sup_of_le_normalizer (hU0₂.trans
      (unitFiltration_zero_le_normalizer_unitFiltration S₂.chain 1)),
      ← Subgroup.inf_relIndex_right, hinfU]
  -- `[J₂ : J¹₂] = c`
  have hnorm₂ : relativeUnitFiltration S₂.chain S₂.b 0 ≤
      Subgroup.normalizer (J1₂ : Set G) :=
    relativeUnitFiltration_le_normalizer_simpleJGroup le_rfl S₂.n S₂.b q₂.tail hK₂ 0
  rw [hU0b] at hnorm₂
  have hinf₂ : J1₂ ⊓ U0₂ = U1₂ := by
    rw [← hU0b, ← hU1b]
    apply le_antisymm
    · rintro g ⟨hJ, hc, -⟩
      exact (simpleJGroup_one_inf_centralizerUnitGroup S₂.chain S₂.n S₂.b q₂.tail).le ⟨hJ, hc⟩
    · intro g hg
      exact ⟨relativeUnitFiltration_one_le_simpleJGroup_one _ _ _ _ hg,
        hg.1, S₂.chain.unitFiltration_antitone (Nat.zero_le 1) hg.2⟩
  have hJJ : J1₂.relIndex J₂ = U1₂.relIndex U0₂ := by
    rw [hJ₂, relIndex_sup_of_le_normalizer hnorm₂, ← Subgroup.inf_relIndex_right, hinf₂]
  -- `[P : Q] = c`
  have hnorm₁ : U0₂ ≤ Subgroup.normalizer (J1₁ : Set G) :=
    relativeUnitFiltration_le_normalizer_simpleJGroup hA S₁.n S₁.b q₁.tail hK₁ 0
  have hnorm₁' : U1₂ ≤ Subgroup.normalizer (J1₁ : Set G) := hU12.trans hnorm₁
  have hU₁₂ : U1₁ ≤ U1₂ := fun g hg => ⟨hg.1, hΓ₁ hg.2⟩
  have hinf₁ : J1₁ ⊓ U0₂ = U1₁ := by
    apply le_antisymm
    · rintro g ⟨hJ, hc, -⟩
      exact (simpleJGroup_one_inf_centralizerUnitGroup S₁.chain S₁.n S₁.b q₁.tail).le ⟨hJ, hc⟩
    · intro g hg
      exact ⟨relativeUnitFiltration_one_le_simpleJGroup_one _ _ _ _ hg, hU12 (hU₁₂ hg)⟩
  have hinf₁' : J1₁ ⊓ U1₂ = U1₁ := by
    apply le_antisymm
    · rintro g ⟨hJ, hc, -⟩
      exact (simpleJGroup_one_inf_centralizerUnitGroup S₁.chain S₁.n S₁.b q₁.tail).le ⟨hJ, hc⟩
    · intro g hg
      exact ⟨relativeUnitFiltration_one_le_simpleJGroup_one _ _ _ _ hg, hU₁₂ hg⟩
  have hJP : J1₁.relIndex P = U1₁.relIndex U0₂ := by
    show J1₁.relIndex (U0₂ ⊔ J1₁) = _
    rw [relIndex_sup_of_le_normalizer hnorm₁, ← Subgroup.inf_relIndex_right, hinf₁]
  have hJQ : J1₁.relIndex Q = U1₁.relIndex U1₂ := by
    show J1₁.relIndex (U1₂ ⊔ J1₁) = _
    rw [relIndex_sup_of_le_normalizer hnorm₁', ← Subgroup.inf_relIndex_right, hinf₁']
  have hx0 : J1₁.relIndex Q ≠ 0 := by
    obtain ⟨m₁, hm₁, -, hmJ₁⟩ := exists_unitFiltration_le_simpleGroups S₁.chain S₁.n S₁.b q₁.tail
      ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).1 1).1
      ((simpleStratumGroupProperties F V S₁ hr₁ hs₁ q₁).1 1).2
    obtain ⟨m₃, hm₃, h₃⟩ := LatticeChain.exists_unitFiltration_le S₁.chain S₂.chain hm₁
    intro h
    exact S₂.chain.unitFiltration_relIndex_one_ne_zero hm₃
      (Subgroup.relIndex_eq_zero_of_le_right hQΓ₁
        (Subgroup.relIndex_eq_zero_of_le_left (h₃.trans hmJ₁) h))
  have hmulJ := Subgroup.relIndex_mul_relIndex J1₁ Q P le_sup_right hQP
  have hmulU := Subgroup.relIndex_mul_relIndex U1₁ U1₂ U0₂ hU₁₂ hU12
  have hQP' : Q.relIndex P = U1₂.relIndex U0₂ := by
    rw [hJQ, hJP, ← hmulU] at hmulJ
    rw [hJQ] at hx0
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx0) hmulJ
  -- assembly
  have h1 := Subgroup.relIndex_mul_relIndex Q P Γ hQP hPΓ
  have h2 := Subgroup.relIndex_mul_relIndex Q Γ₁ Γ hQΓ₁ hΓ₁Γ
  have h3 := Subgroup.relIndex_mul_relIndex J1₂ J₂ Γ hJ1₂J₂ hJ₂Γ
  have h4 := Subgroup.relIndex_mul_relIndex J1₂ Γ₁ Γ hJ1₂Γ₁ hΓ₁Γ
  rw [hQP', ← h2, hΓΓ₁] at h1
  rw [hJJ, ← h4, hΓΓ₁] at h3
  set c := U1₂.relIndex U0₂ with hc
  have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
  have key : c * (P.relIndex Γ * d₁) = c * (J₂.relIndex Γ * d₂) := by
    calc c * (P.relIndex Γ * d₁) = Q.relIndex Γ₁ * c * d₁ := by rw [← mul_assoc, h1]
      _ = Q.relIndex Γ₁ * d₁ * c := by ring
      _ = J1₂.relIndex Γ₁ * d₂ * c := by rw [hdeg]
      _ = J1₂.relIndex Γ₁ * c * d₂ := by ring
      _ = c * (J₂.relIndex Γ * d₂) := by rw [← h3, mul_assoc]
  refine ⟨Nat.eq_of_mul_eq_mul_left hcpos key, ?_, ?_⟩
  · intro h0
    change P.relIndex Γ = 0 at h0
    have : Q.relIndex Γ₁ * c = 0 := by rw [← h1, h0, mul_zero]
    exact (mul_ne_zero hQfin hc0) this
  · intro h0
    change J₂.relIndex Γ = 0 at h0
    have hJ1fin : J1₂.relIndex Γ₁ ≠ 0 := by
      obtain ⟨m₂, hm₂, -, hmJ₂⟩ := exists_unitFiltration_le_simpleGroups S₂.chain S₂.n S₂.b
        q₂.tail ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1).1
        ((simpleStratumGroupProperties F V S₂ hr₂ hs₂ q₂).1 1).2
      exact fun h => S₂.chain.unitFiltration_relIndex_one_ne_zero hm₂
        (Subgroup.relIndex_eq_zero_of_le_left hmJ₂ h)
    have : J1₂.relIndex Γ₁ * c = 0 := by rw [← h3, h0, mul_zero]
    exact (mul_ne_zero hJ1fin hc0) this

end Langlands.BushnellKutzko
