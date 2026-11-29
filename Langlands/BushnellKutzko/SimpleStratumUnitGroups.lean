import Langlands.BushnellKutzko.BetaExtension
import Langlands.BushnellKutzko.SimpleStratumGroupPropertiesProof

/-! # Unit group inclusions and decompositions for simple strata -/

noncomputable section

open ValuativeRel
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- Both lattices of a simple stratum contain a step of the radical filtration. -/
theorem exists_endFiltration_le_simpleLattices (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A) : ∃ m : ℤ, L.endFiltration m ≤ simpleHLattice L n β tail ∧
      L.endFiltration m ≤ simpleJLattice L n β tail := by
  induction tail generalizing β with
  | nil =>
    refine ⟨max (simpleHCutoff n) (simpleJCutoff n), ?_, ?_⟩
    · exact (L.endFiltration_antitone (le_max_left _ _)).trans le_sup_right
    · exact (L.endFiltration_antitone (le_max_right _ _)).trans le_sup_right
  | cons γ tail ih =>
    obtain ⟨m, hH, hJ⟩ := ih γ
    let r := finiteCriticalDepth L n β
    refine ⟨max m (max (simpleHCutoff r) (simpleJCutoff r)), ?_, ?_⟩
    · refine le_trans ?_ le_sup_right
      exact le_inf ((L.endFiltration_antitone (le_max_left _ _)).trans hH)
        (L.endFiltration_antitone ((le_max_left _ _).trans (le_max_right _ _)))
    · refine le_trans ?_ le_sup_right
      exact le_inf ((L.endFiltration_antitone (le_max_left _ _)).trans hJ)
        (L.endFiltration_antitone ((le_max_right _ _).trans (le_max_right _ _)))

theorem one_mem_simpleLattices (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A) (tail : List A) :
    (1 : A) ∈ simpleHLattice L n β tail ∧ (1 : A) ∈ simpleJLattice L n β tail := by
  have hc : (1 : A) ∈ centralizerLattice L β 0 :=
    ⟨L.mem_order_iff_mem_endFiltration.1 (one_mem _), by simp [adjointMap]⟩
  cases tail <;> exact ⟨Submodule.mem_sup_left hc, Submodule.mem_sup_left hc⟩

/-- A deep unit group lies in `H¹(β, 𝔄)` and `J¹(β, 𝔄)`, given their carrier formulas. -/
theorem exists_unitFiltration_le_simpleGroups (L : LatticeChain 𝒪[F] F V) (n : ℤ) (β : A)
    (tail : List A)
    (hcarH : (simpleHGroup L n β tail 1 : Set G) = simpleHCarrier L n β tail 1)
    (hcarJ : (simpleJGroup L n β tail 1 : Set G) = simpleJCarrier L n β tail 1) :
    ∃ m : ℕ, 1 ≤ m ∧ L.unitFiltration m ≤ simpleHGroup L n β tail 1 ∧
      L.unitFiltration m ≤ simpleJGroup L n β tail 1 := by
  obtain ⟨m, hH, hJ⟩ := exists_endFiltration_le_simpleLattices L n β tail
  have hm : m ≤ ((max m.toNat 1 : ℕ) : ℤ) := by omega
  obtain ⟨hOneH, hOneJ⟩ := one_mem_simpleLattices L n β tail
  refine ⟨max m.toNat 1, le_max_right _ _, fun g hg => ?_, fun g hg => ?_⟩
  · change g ∈ (simpleHGroup L n β tail 1 : Set G)
    rw [hcarH]
    exact ⟨L.unitFiltration_antitone (le_max_right _ _) hg,
      sub_add_cancel (g : A) 1 ▸ add_mem (hH (L.endFiltration_antitone hm hg.2.2)) hOneH⟩
  · change g ∈ (simpleJGroup L n β tail 1 : Set G)
    rw [hcarJ]
    exact ⟨L.unitFiltration_antitone (le_max_right _ _) hg,
      sub_add_cancel (g : A) 1 ▸ add_mem (hJ (L.endFiltration_antitone hm hg.2.2)) hOneJ⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open scoped Classical in
/-- The relative units and `J^1` give the product decomposition of `J`. -/
theorem simpleJ_factors_of_group_properties (S : Stratum 𝒪[F] F V)
    (q : S.DefiningSequenceChoice) (hGroups : SimpleStratumGroupPropertiesStatement.{uF, uV})
    (hr : S.r = 0) (hS : S.IsSimple) :
    ∀ x ∈ simpleJ S.chain S.n S.b q.tail, ∃ u ∈ relativeUnitFiltration S.chain S.b 0,
      ∃ j ∈ simpleJGroup S.chain S.n S.b q.tail 1, u * j = x := by
  by_cases hβ : elementAlgebra S.b = ⊥
  · intro x hx
    have hUnit : x ∈ S.chain.unitFiltration 0 :=
      simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 0 hx
    have hmem : S.b ∈ (⊥ : Subalgebra F (Module.End F V)) := by
      rw [← hβ]
      exact Algebra.self_mem_adjoin_singleton F S.b
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hmem
    have hc : x ∈ centralizerUnitGroup S.b := by
      change Commute S.b (x : Module.End F V)
      rw [← ha]
      exact Algebra.commutes a _
    exact ⟨x, ⟨hc, hUnit⟩, 1, one_mem _, mul_one x⟩
  · let k := sSup (criticalIndexSet S.chain S.b)
    have hzero : k < 0 := by
      have h := hS.2
      rw [hr, neg_zero, criticalExponent, ite_eq_right hβ] at h
      exact WithBot.coe_lt_coe.mp h
    have hdepth : finiteCriticalDepth S.chain S.n S.b = -k := by
      simp only [finiteCriticalDepth, simpleCriticalDepth, criticalExponent, ite_eq_right hβ,
        k, WithTop.untopD_coe]
    let cutoff := simpleJCutoff (finiteCriticalDepth S.chain S.n S.b)
    have hcut : 1 ≤ cutoff := by
      dsimp [cutoff, simpleJCutoff]
      omega
    have hprod := ((hGroups F V S hr hS q).2.1 hβ).2 0
      (show ((0 : ℕ) : ℤ) ≤ cutoff from by omega)
    intro x hx
    change x ∈ (simpleJ S.chain S.n S.b q.tail : Set G) at hx
    rw [hprod] at hx
    obtain ⟨u, hu, j, hj, heq⟩ := Set.mem_mul.mp hx
    exact ⟨u, hu, j, simpleJGroup_antitone S.chain S.n S.b q.tail
      (show 1 ≤ cutoff.toNat from by omega) hj, heq⟩

/-- `J(β, 𝔄) = U(𝔅) J¹(β, 𝔄)` for a simple stratum `[𝔄, n, 0, β]`. -/
theorem simpleJ_eq_relativeUnitFiltration_sup (S : Stratum 𝒪[F] F V) (hr : S.r = 0)
    (hs : S.IsSimple) (q : S.DefiningSequenceChoice) :
    simpleJ S.chain S.n S.b q.tail =
      relativeUnitFiltration S.chain S.b 0 ⊔ simpleJGroup S.chain S.n S.b q.tail 1 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, j, hj, rfl⟩ :=
      simpleJ_factors_of_group_properties S q simpleStratumGroupProperties hr hs x hx
    exact mul_mem (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right hj)
  · exact sup_le (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
      (simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail)

end Langlands.BushnellKutzko
