import Langlands.BushnellKutzko.PureStratumApproximationImprovementSteps
import Langlands.BushnellKutzko.RefinementElementExactness
import Langlands.BushnellKutzko.SubfieldPeriodOneCoarsening

/-! # Simple strata on relative overorders -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

set_option maxHeartbeats 800000 in
/-- Put the same parameter of a depth-zero simple stratum on the relative
period-one coarsening, with the level scaled by the base periods. -/
theorem exists_simple_stratum_on_relative_period_one
    (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hS : S.IsSimple) :
    letI := hS.1.1.fst.toField
    ∃ T : Stratum 𝒪[F] F V, T.r = 0 ∧ T.b = S.b ∧ T.IsSimple ∧
      T.n * S.chain.period = S.n * T.chain.period ∧
      T.chain.lattice 0 = S.chain.lattice 0 ∧
      T.chain.period = subfieldRamificationIndex F (elementAlgebra S.b) ∧
      S.chain.unitFiltration 0 ≤ T.chain.unitFiltration 0 ∧
      T.chain.unitFiltration 1 ≤ S.chain.unitFiltration 1 ∧
      ∃ C : LatticeChain (subfieldIntegers F (elementAlgebra S.b)) (elementAlgebra S.b) V,
        C.period = 1 ∧ ∀ i : ℤ, (C.lattice i : Set V) = T.chain.lattice i := by
  let _ := hS.1.1.fst.toField
  let E := elementAlgebra S.b
  let _ := S.chain.finiteDimensional
  let _ := S.chain.finiteDimensional_subfield E
  obtain ⟨M, hM, hzero, hperiod, hU, hU1, C, hC, hlat⟩ :=
    LatticeChain.subfieldPeriodOneCoarsening F E V S.chain hS.1.1.snd
  have hnorm : (0 : ℤ) * S.chain.period ≤ S.r * M.period := by simp [hr]
  obtain ⟨T, hTM, hTr, hTb, hTs, hTn⟩ := PureApproximation.exists_simple_of_normalized
    S hS (subfieldEmbedding_elementGenerator S.b hS.1.1.fst)
    (adjoin_elementGenerator S.b) M hM hnorm
  rw [← hTM] at hTn hzero hperiod hU hU1 hlat
  exact ⟨T, hTr, hTb, hTs, hTn, hzero, hperiod, hU, hU1, C, hC, hlat⟩

set_option maxHeartbeats 800000 in
/-- A chain normalized by the units of a subfield has a coarsening of relative period one whose
lattices are lattices of the original chain. -/
theorem LatticeChain.exists_subfieldPeriodOneCoarsening_refining (E : Type*) [Field E]
    [Algebra F E] [Module E V] [IsScalarTower F E V] (L : LatticeChain 𝒪[F] F V)
    (hE : ∀ a : Eˣ, subfieldUnits F E V a ∈ L.stabilizer) :
    ∃ M : LatticeChain 𝒪[F] F V,
      (∀ a : Eˣ, subfieldUnits F E V a ∈ M.stabilizer) ∧
      (∀ i : ℤ, ∃ j : ℤ, L.lattice j = M.lattice i) ∧
      M.period = subfieldRamificationIndex F E := by
  let _ := L.finiteDimensional_subfield E
  let _ := subfieldIntegers_isDiscreteValuationRing F E
  let _ := subfieldIntegers_isFractionRing F E
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (subfieldIntegers F E)
  let π := subfieldIntegerUnit E hϖ.ne_zero
  let r := (L.fieldShift E hE π).toAdd
  let d := r.toNat
  let e := subfieldRamificationIndex F E
  have hr : 0 < r := L.fieldShift_uniformizer_pos E hE hϖ
  have hd : (d : ℤ) = r := Int.toNat_of_nonneg hr.le
  have hd' : 0 < d := by
    have h : 0 < (d : ℤ) := hd.symm ▸ hr
    exact_mod_cast h
  have hperiod : L.period = d * e := by
    have h : r * (e : ℤ) = (L.period : ℤ) := L.fieldShift_uniformizer_mul_ramification E hE hϖ
    rw [← hd] at h
    exact_mod_cast h.symm
  let M := L.coarsen d e hd' hperiod
  have hM (a : Eˣ) : subfieldUnits F E V a ∈ M.stabilizer := by
    obtain ⟨k, u, hu⟩ := subfieldUnit_factorization E hϖ a
    have ha : L.stabilizerValuation ⟨subfieldUnits F E V a, hE a⟩ = r * k :=
      L.fieldShift_eq_mul_of_factorization E hE hϖ.ne_zero hu
    intro i
    refine ⟨i + k, ?_⟩
    change (L.lattice (i * d)).map
      (((subfieldUnits F E V a : (Module.End F V)ˣ) : Module.End F V).restrictScalars 𝒪[F]) =
      L.lattice ((i + k) * d)
    rw [show (L.lattice (i * d)).map
        (((subfieldUnits F E V a : (Module.End F V)ˣ) : Module.End F V).restrictScalars 𝒪[F]) =
        L.lattice (i * d + L.stabilizerValuation ⟨subfieldUnits F E V a, hE a⟩)
      from L.map_lattice_stabilizer ⟨_, hE a⟩ (i * d), ha, ← hd, add_mul, mul_comm (d : ℤ) k]
  exact ⟨M, hM, fun i => ⟨i * d, rfl⟩, L.period_coarsen hd' hperiod⟩

set_option maxHeartbeats 800000 in
/-- A depth-zero simple stratum has a simple stratum with the same parameter on a chain of
relative period one whose lattices are lattices of the original chain. -/
theorem exists_simple_stratum_period_one_refining (S : Stratum 𝒪[F] F V) (hr : S.r = 0)
    (hS : S.IsSimple) :
    ∃ T : Stratum 𝒪[F] F V, T.r = 0 ∧ T.b = S.b ∧ T.IsSimple ∧
      (∀ i : ℤ, ∃ j : ℤ, S.chain.lattice j = T.chain.lattice i) ∧
      T.chain.period = elementRamificationIndex F T.b := by
  classical
  let _ := hS.1.1.fst.toField
  let E := elementAlgebra S.b
  let _ := S.chain.finiteDimensional
  let _ := S.chain.finiteDimensional_subfield E
  obtain ⟨M, hM, href, hperiod⟩ :=
    LatticeChain.exists_subfieldPeriodOneCoarsening_refining E S.chain hS.1.1.snd
  have hnorm : (0 : ℤ) * S.chain.period ≤ S.r * M.period := by simp [hr]
  obtain ⟨T, hTM, hTr, hTb, hTs, -⟩ := PureApproximation.exists_simple_of_normalized
    S hS (subfieldEmbedding_elementGenerator S.b hS.1.1.fst)
    (adjoin_elementGenerator S.b) M hM hnorm
  rw [← hTM] at href hperiod
  refine ⟨T, hTr, hTb, hTs, href, ?_⟩
  rw [hperiod, hTb]
  unfold elementRamificationIndex
  simp only [hS.1.1.fst, ↓reduceDIte]
  rfl

end Langlands.BushnellKutzko
