import Langlands.BushnellKutzko.SplitTypeJacquet.BlockChainLayers
import Langlands.BushnellKutzko.SplitTypeJacquet.LayerBasis
import Langlands.BushnellKutzko.FundamentalStratumPowerCondition

/-! # Reordering the jumps of a lattice chain -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]
  (L : LatticeChain 𝒪[F] F V) {d : Fin L.period → ℕ}
  (b : ∀ i : Fin L.period, Module.Basis (Fin (d i)) 𝓀[F] (L.Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (σ : Equiv.Perm (Fin L.period))

/-- Coordinates in the adapted basis, indexed in the order prescribed by `σ`. -/
def reorderedCoordinates : V ≃ₗ[F] ((Σ i : Fin L.period, Fin (d (σ i))) → F) :=
  ((adaptedBasis L b hϖ).reindex
    (Equiv.sigmaCongrLeft (β := fun i => Fin (d i)) σ).symm).equivFun

include b in
private theorem jump_surjective :
    Function.Surjective (Sigma.fst : (Σ i : Fin L.period, Fin (d (σ i))) → Fin L.period) := by
  intro i
  have := L.layer_nontrivial ((σ i : ℕ) : ℤ)
  obtain ⟨k⟩ := (b (σ i)).index_nonempty
  exact ⟨⟨i, k⟩, rfl⟩

/-- The chain that makes the blocks of the adapted basis jump in the order `σ`. -/
def reorderedChain : LatticeChain 𝒪[F] F V :=
  (LatticeChain.blockChain hϖ Sigma.fst L.period_pos (jump_surjective L b σ)).linearEquivMap
    (reorderedCoordinates L b hϖ σ).symm

theorem reorderedChain_period : (reorderedChain L b hϖ σ).period = L.period := by
  rw [reorderedChain, LatticeChain.period_linearEquivMap, LatticeChain.period_blockChain]

/-- In the reordered coordinates the jump of block `i` is the step from `i` to `i+1`. -/
theorem mem_reorderedChain_firstPeriod (s : ℕ) (hs : s ≤ L.period) (v : V) :
    v ∈ (reorderedChain L b hϖ σ).lattice (s : ℤ) ↔
      ∀ p, valuation F (reorderedCoordinates L b hϖ σ v p) ≤ 1 ∧
        ((p.1 : ℕ) < s → valuation F (reorderedCoordinates L b hϖ σ v p) < 1) := by
  rw [reorderedChain, LatticeChain.mem_linearEquivMap, LinearEquiv.symm_symm]
  exact LatticeChain.mem_blockChain_firstPeriod hϖ _ L.period_pos (jump_surjective L b σ) hs _

theorem reorderedChain_lattice_zero : (reorderedChain L b hϖ σ).lattice 0 = L.lattice 0 := by
  ext v
  change v ∈ (reorderedChain L b hϖ σ).lattice ((0 : ℕ) : ℤ) ↔
    v ∈ L.lattice ((0 : ℕ) : ℤ)
  rw [mem_reorderedChain_firstPeriod L b hϖ σ 0 (Nat.zero_le _),
    mem_lattice_iff_repr L b hϖ (Nat.zero_le _)]
  simp only [Nat.not_lt_zero, false_implies, and_true]
  let e := Equiv.sigmaCongrLeft (β := fun i => Fin (d i)) σ
  change (∀ p, valuation F (((adaptedBasis L b hϖ).reindex e.symm).repr v p) ≤ 1) ↔ _
  simp only [Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.forall_congr_left e,
    Equiv.apply_symm_apply]

theorem reorderedChain_lattice_period_multiple (t : ℤ) :
    (reorderedChain L b hϖ σ).lattice (t * L.period) = L.lattice (t * L.period) := by
  ext v
  have hC := (reorderedChain L b hϖ σ).zpow_smul_mem_iff hϖ (-t) (x := v) (j := 0)
  have hL := L.zpow_smul_mem_iff hϖ (-t) (x := v) (j := 0)
  rw [reorderedChain_period, reorderedChain_lattice_zero] at hC
  have hi : (0 : ℤ) - (L.period : ℤ) * (-t) = t * (L.period : ℤ) := by ring
  rw [hi] at hC hL
  exact hC.symm.trans hL

/-- The residue-coordinate basis of each layer of the reordered chain. -/
def reorderedLayerBasis (i : Fin L.period) :
    Module.Basis (Fin (d (σ i))) 𝓀[F] ((reorderedChain L b hϖ σ).Layer ((i : ℕ) : ℤ)) :=
  LatticeChain.blockLayerBasis _ (reorderedCoordinates L b hϖ σ)
    (mem_reorderedChain_firstPeriod L b hϖ σ) i

end Langlands.BushnellKutzko.SplitTypeJacquet
