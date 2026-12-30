import Langlands.Stabilization.Geometric.OrdinaryGeometricComparison
import Langlands.Stabilization.Geometric.OrdinaryLevelInductionProof
import Langlands.Stabilization.Geometric.OrdinaryTraceInductionProof
import Langlands.Stabilization.Geometric.OrdinarySL2Proof

/-! # Combining level induction and trace induction -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

/-- The level comparison gives the smaller orbital stability hypotheses for
trace induction. At a setting satisfying `GlobalOne` it also identifies the
orbital term of the full endoscopic trace. -/
theorem ordinaryGeometricComparison : OrdinaryGeometricComparisonStatement := by
  intro F _ _ _ A H U D P R Y Q L
  have levels := ordinaryLevelInduction H Y Q L.levels fun i hi e => by
    obtain ⟨hn, ho⟩ := L.auxiliary i hi e
    exact ⟨hn, L.products _ hn, ho⟩
  have prime : ∀ i ∈ Q, D.GlobalOne i → D.GlobalOnePrime i := by
    intro i hi
    obtain ⟨_, _, _, hg⟩ := levels i hi
    exact hg (L.products i hi)
  have inputs : R.Inputs := by
    refine ⟨?_, ?_, L.localBelow, L.invariant, L.support, L.rows⟩
    · intro i j
      obtain ⟨m, hm, ho, he⟩ := L.levi i j
      refine ⟨⟨m, he⟩, ?_, L.weights i j⟩
      have eq : U.problem m = ((D.L i.val).levi j).M := congrArg Sigma.fst he
      obtain ⟨_, _, _, hs, _⟩ := prime m hm ho
      rwa [eq] at hs
    · intro i e
      obtain ⟨hn, ho⟩ := L.auxiliary i.val (L.included i.property) e
      obtain ⟨_, _, _, hs, _⟩ := prime _ hn ho
      exact hs ((A.transfers i.val).aux e).quasiSplit
  obtain ⟨hu, hex⟩ := ordinaryTraceInduction H R inputs
  refine ⟨fun i hi => ⟨levels i hi, prime i hi⟩, inputs, hu, fun T ht => ⟨hex T ht, ?_⟩⟩
  intro i ho
  obtain ⟨below, step, ⟨equations, differences, identity⟩, criterion⟩ := hex T ht i
  have hg := prime i.val (L.included i.property) ho
  have hform (f : i.val.val.T.space) := hg.2.2.1 ⟨f, Submodule.mem_top⟩
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro f
    rw [← hform f]
    exact sub_eq_iff_eq_add'.mp (differences f).2.1
  · intro q hl
    refine ⟨(criterion q hl).mpr (hg.2.2.2.1 q), fun f => ?_⟩
    exact sub_eq_iff_eq_add'.mp ((identity q hl).1 f)
  · intro M
    obtain ⟨_, q, h, hw, hr, T', hT', _⟩ :=
      ordinarySL2 H D i.val (R.X i) M (R.below T i) (R.I i) below step
    have eq : T' = T i :=
      ((ordinaryTrace H U i.val (R.I i) (R.below T i)).1.mp below).unique hT'.1 (ht i)
    subst T'
    refine ⟨q, h, hw, hr, fun f => ?_⟩
    obtain ⟨_, h₁, h₂, h₃, h₄, _⟩ := hT'.2.2 f
    refine ⟨h₁, h₂, ?_, sub_eq_iff_eq_add'.mp h₄⟩
    rw [← equations.1 q, ← hform f]
    exact sub_eq_iff_eq_add'.mp h₃

end Langlands.Stabilization.Geometric
