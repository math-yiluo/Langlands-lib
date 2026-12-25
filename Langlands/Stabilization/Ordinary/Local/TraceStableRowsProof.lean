import Langlands.Stabilization.Ordinary.Local.TraceStableRows
import Langlands.Stabilization.Ordinary.Local.StableOrbitalMatchingProof
import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameterProof
import Langlands.Stabilization.Ordinary.Local.FinitePlaceGermLiftingProof
import Langlands.Global.CompletionPadic
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation
import Langlands.Stabilization.Geometric.KGroupCentre

/-! # Stable projection and stable cutoffs -/

open Filter Topology Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Stabilization.Local.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

private theorem compact_trace_cut {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    {J : Type s} {C U : Set (J → AtPlace F (Sum.inr v))}
    (hC : IsCompact C) (hU : U ∈ 𝓝ˢ C) :
    ∃ W ∈ 𝓝ˢ C, W ⊆ U ∧ IsClopen W := by
  have hdim : ZeroDimensionalSpace (AtPlace F (Sum.inr v)) := by
    let : ValuativeRel (FiniteCompletion F v) := (CompletionPadic.topologicalData v).valuativeRel
    have : IsNonarchimedeanLocalField (FiniteCompletion F v) := (CompletionPadic.topologicalData v).localField
    have : TotallyDisconnectedSpace (FiniteCompletion F v) :=
      Langlands.LocalField.nonarchimedeanLocalFieldTotallyDisconnected _
    exact inferInstanceAs (ZeroDimensionalSpace (FiniteCompletion F v))
  have box (c : C) : ∃ W, IsClopen W ∧ c.val ∈ W ∧ W ⊆ U := by
    obtain ⟨W, ⟨V, S, hV, rfl⟩, hc, hw⟩ := (isTopologicalBasis_pi
      (fun _ : J => isTopologicalBasis_isClopen (X := AtPlace F (Sum.inr v)))).mem_nhds_iff.mp
        (mem_nhdsSet_iff_forall.mp hU _ c.property)
    refine ⟨_, ?_, hc, hw⟩
    rw [Set.pi_def]
    exact S.finite_toSet.isClopen_biInter fun i hi => (show IsClopen (V i) from hV i hi).preimage
      (continuous_apply i)
  choose W hcl hx hw using box
  obtain ⟨S, hS⟩ := hC.elim_finite_subcover W (fun i => (hcl i).isOpen)
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  have hc : IsClopen (⋃ i ∈ S, W i) := isClopen_biUnion_finset fun i _ => hcl i
  exact ⟨_, hc.isOpen.mem_nhdsSet.mpr hS, Set.iUnion₂_subset fun i _ => hw i, hc⟩

/-- Stable rows in both quotient conventions agree, and trace cutoffs are
available on compact sets of parameters at finite places. -/
theorem traceStableRows : TraceStableRowsStatement.{s} := by
  constructor
  · intro F _ _ v H m hc D A B s T ht
    have he (i : H.Index) : stableRow A s i = T.dualMap (B.eval i) := by
      let k : (stableRows m hc D).regular := ⟨i, Set.mem_univ _⟩
      exact (dualMap_eval ht k).symm
    have hk : stableKernel A s = LinearMap.ker T := by
      apply Submodule.ext
      intro f
      change f ∈ (⨅ i, LinearMap.ker (stableRow A s i)) ↔ _
      rw [Submodule.mem_iInf, LinearMap.mem_ker]
      constructor
      · intro hf
        apply (stableOrbitalMatching.{0} F v H m hc D).1.eq_of_eval_eq
        intro k
        rw [map_zero]
        change T.dualMap (B.eval k.val) f = 0
        exact (LinearMap.congr_fun (he k.val).symm f).trans (LinearMap.mem_ker.mp (hf k.val))
      · intro hf i
        apply LinearMap.mem_ker.mpr
        exact (LinearMap.congr_fun (he i) f).trans
          ((congrArg (B.eval i) hf).trans (map_zero _))
    refine ⟨he, hk, ?_, ?_⟩
    · change (stableKernel A s).dualAnnihilator = _
      rw [hk, LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    · intro V
      change Submodule.span ℂ (stableRow A s '' V) =
        (Submodule.span ℂ (B.eval '' V)).map T.dualMap
      rw [Submodule.map_span]
      apply congrArg (Submodule.span ℂ)
      apply Set.Subset.antisymm
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨B.eval i, ⟨i, hi, rfl⟩, (he i).symm⟩
      · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, he i⟩
  · intro F _ _ v H m hc D J n ρ hZ p C hC U hU
    obtain ⟨W, hW, hsub, hcl⟩ := compact_trace_cut v hC hU
    have hp (i) := orbitalTraceParameter _ (H.C i) J (n i) (ρ i)
    refine ⟨W, hW, hsub, ?_, ?_⟩
    · intro i j hj
      have he : p j = p i := stableRows_support m hc D _ p
        (fun i x y h => (hp i).2.1 x.val y.val h) ⟨i, Set.mem_univ _⟩ j hj
      rw [he]
    · intro f
      obtain ⟨b, hb⟩ := finitePlace_cut m hc (fun i => orbitalTraces (H.C i) (n i) (ρ i))
        (fun i => (hp i).1) (fun i z => (hp i).2.2.2.2 _ (hZ i z))
        (fun i => (hp i).2.2.2.1) W hcl f
      exact ⟨b, fun i => (hb i).1, fun i => (hb i).2⟩

end Langlands.Stabilization.Ordinary.Local
