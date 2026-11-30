import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerChain
import Langlands.BushnellKutzko.SplitTypeJacquet.ReorderedChain
import Langlands.BushnellKutzko.SubfieldPeriodOneCoarsening

/-! # Reordered relative chains and their common period-one coarsening -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (φ : subfieldIntegers F E ≃+* 𝒪[E])
  (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)

include hφ in
omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [IsDiscreteValuationRing (subfieldIntegers F E)] in
private theorem compatible_symm (a : 𝒪[E]) :
    algebraMap (subfieldIntegers F E) E (φ.symm a) = algebraMap 𝒪[E] E a := by
  rw [← hφ, RingEquiv.apply_symm_apply]

/-- View an `𝒪[E]`-chain as an `𝒪[F]`-chain, using the compatible identification of integer rings. -/
def liftValuationChain (D : LatticeChain 𝒪[E] E V) : LatticeChain 𝒪[F] F V :=
  PureApproximation.liftChain (D.transfer φ.symm (compatible_symm φ hφ))

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)] in
theorem liftValuationChain_normalized (D : LatticeChain 𝒪[E] E V) (a : Eˣ) :
    subfieldUnits F E V a ∈ (liftValuationChain φ hφ D).stabilizer :=
  PureApproximation.liftChain_normalized _ a

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem centralizerChain_liftValuationChain_lattice (D : LatticeChain 𝒪[E] E V) (i : ℤ) :
    (centralizerChain φ hφ (liftValuationChain φ hφ D)
      (liftValuationChain_normalized φ hφ D)).lattice i = D.lattice i :=
  SetLike.coe_injective rfl

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem centralizerChain_liftValuationChain (D : LatticeChain 𝒪[E] E V) :
    centralizerChain φ hφ (liftValuationChain φ hφ D)
      (liftValuationChain_normalized φ hφ D) = D := by
  cases D
  rfl

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem centralizerChain_liftValuationChain_period (D : LatticeChain 𝒪[E] E V) :
    (centralizerChain φ hφ (liftValuationChain φ hφ D)
      (liftValuationChain_normalized φ hφ D)).period = D.period :=
  congrArg LatticeChain.period (centralizerChain_liftValuationChain φ hφ D)

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem period_eq_ramification_mul_centralizerPeriod (L : LatticeChain 𝒪[F] F V)
    (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    L.period = subfieldRamificationIndex F E * (centralizerChain φ hφ L hL).period := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  have hperiod : (L.period : ℤ) =
      (subfieldRamificationIndex F E : ℤ) * ((centralizerChain φ hφ L hL).period : ℤ) := by
    rw [centralizerChain_period, LatticeChain.subfieldChain_period_eq_shift L E hL hϖ, mul_comm]
    exact (L.fieldShift_uniformizer_mul_ramification E hL hϖ).symm
  exact_mod_cast hperiod

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coarsening_unitBounds (L M : LatticeChain 𝒪[F] F V) {d e : ℕ}
    (hd : 0 < d) (he : L.period = d * e) (hM : ∀ i, M.lattice i = L.lattice (i * d)) :
    L.unitFiltration 0 ≤ M.unitFiltration 0 ∧ M.unitFiltration 1 ≤ L.unitFiltration 1 := by
  let N := L.coarsen d e hd he
  have hMN (i : ℤ) : (M.lattice i : Set V) = N.lattice i :=
    congrArg SetLike.coe (hM i)
  have heq (k : ℕ) : M.unitFiltration k = N.unitFiltration k := by
    ext g
    simp only [LatticeChain.mem_unitFiltration, LatticeChain.mem_order_iff_mem_endFiltration,
      LatticeChain.mem_endFiltration_congr hMN]
  rw [heq, heq]
  exact L.unitFiltration_coarsen_bounds hd he

variable (L : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer)
  {d : Fin (centralizerChain φ hφ L hL).period → ℕ}
  (b : ∀ i : Fin (centralizerChain φ hφ L hL).period,
    Module.Basis (Fin (d i)) 𝓀[E] ((centralizerChain φ hφ L hL).Layer ((i : ℕ) : ℤ)))
  {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ) (σ : Equiv.Perm (Fin (centralizerChain φ hφ L hL).period))

local notation "C" => (centralizerChain φ hφ L hL)
local notation "D" => (reorderedChain C b hϖ σ)
local notation "C₁" =>
  (LatticeChain.coarsen C (LatticeChain.period C) 1 (LatticeChain.period_pos C)
    (Eq.symm (Nat.mul_one _)))

/-- The chain over `𝒪[F]` whose relative jumps are reordered by `σ`. -/
def reorderedLift : LatticeChain 𝒪[F] F V := liftValuationChain φ hφ D

theorem reorderedLift_normalized (a : Eˣ) :
    subfieldUnits F E V a ∈ (reorderedLift φ hφ L hL b hϖ σ).stabilizer :=
  liftValuationChain_normalized φ hφ D a

theorem centralizerChain_reorderedLift :
    centralizerChain φ hφ (reorderedLift φ hφ L hL b hϖ σ)
      (reorderedLift_normalized φ hφ L hL b hϖ σ) = D :=
  centralizerChain_liftValuationChain φ hφ D

/-- The common coarsening keeps the period-multiple lattices of the relative chain. -/
def commonCoarsening : LatticeChain 𝒪[F] F V := liftValuationChain φ hφ C₁

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem commonCoarsening_normalized (a : Eˣ) :
    subfieldUnits F E V a ∈ (commonCoarsening φ hφ L hL).stabilizer :=
  liftValuationChain_normalized φ hφ C₁ a

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem commonCoarsening_centralizerPeriod :
    (centralizerChain φ hφ (commonCoarsening φ hφ L hL)
      (commonCoarsening_normalized φ hφ L hL)).period = 1 := by
  unfold commonCoarsening
  rw [centralizerChain_liftValuationChain_period, LatticeChain.period_coarsen]

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem commonCoarsening_lattice (i : ℤ) :
    (commonCoarsening φ hφ L hL).lattice i = L.lattice (i * (C).period) :=
  SetLike.coe_injective rfl

theorem commonCoarsening_lattice_reordered (i : ℤ) :
    (commonCoarsening φ hφ L hL).lattice i =
      (reorderedLift φ hφ L hL b hϖ σ).lattice (i * (C).period) := by
  apply SetLike.coe_injective
  exact congrArg (fun M : Submodule 𝒪[E] V => (M : Set V))
    (reorderedChain_lattice_period_multiple C b hϖ σ i).symm

omit [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem commonCoarsening_unitBounds :
    L.unitFiltration 0 ≤ (commonCoarsening φ hφ L hL).unitFiltration 0 ∧
      (commonCoarsening φ hφ L hL).unitFiltration 1 ≤ L.unitFiltration 1 :=
  coarsening_unitBounds L _ (C).period_pos
    ((period_eq_ramification_mul_centralizerPeriod φ hφ L hL).trans (Nat.mul_comm _ _))
    (commonCoarsening_lattice φ hφ L hL)

theorem commonCoarsening_reordered_unitBounds :
    (reorderedLift φ hφ L hL b hϖ σ).unitFiltration 0 ≤
        (commonCoarsening φ hφ L hL).unitFiltration 0 ∧
      (commonCoarsening φ hφ L hL).unitFiltration 1 ≤
        (reorderedLift φ hφ L hL b hϖ σ).unitFiltration 1 := by
  apply coarsening_unitBounds _ _ (e := subfieldRamificationIndex F E) (C).period_pos _
    (commonCoarsening_lattice_reordered φ hφ L hL b hϖ σ)
  have hp := period_eq_ramification_mul_centralizerPeriod φ hφ
    (liftValuationChain φ hφ D) (liftValuationChain_normalized φ hφ D)
  rw [centralizerChain_liftValuationChain_period, reorderedChain_period, Nat.mul_comm] at hp
  exact hp

end Langlands.BushnellKutzko.SplitTypeJacquet
