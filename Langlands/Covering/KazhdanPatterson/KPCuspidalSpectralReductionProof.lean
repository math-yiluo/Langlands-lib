import Langlands.Covering.KazhdanPatterson.KPCuspidalSpectralReductionStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalSpectralIsolation
import Langlands.Covering.KazhdanPatterson.KPCuspidalSpectralExhaustion

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis
open IsDedekindDomain NumberField GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

set_option maxHeartbeats 3200000 in
/-- The Hecke spectral comparison implies the finite-place trace identity. -/
theorem kpCuspidalSpectralReduction : KPCuspidalSpectralReductionStatement := by
  intro h K _ _ _ n _ hζ r' hr c hc1 hc ρ J hJ s hs hcoeff hTor _ _ hopen hloc
    ε hε e he heK ν hν hne hfin S hsplit hsph hmetic
  obtain ⟨V₀, hV₀⟩ := h K n hζ r' hr c hc1 hc ρ J hJ s hs hcoeff hTor hopen hloc
    ε hε e he heK ν hν hne hfin S hsplit hsph hmetic
  refine ⟨V₀, ?_⟩
  intro V hV G W _ _ τ D Wt _ _ τt htau μ _ ht
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  let : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  let : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  let : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  let : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  let : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  obtain ⟨B, hirr, horth, hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction ν hν)
    (fun g x => (kpL2RightTranslate ν hν g).norm_map x)
  let P := fun X => IsKPDiscreteAutomorphicRepresentation ν hν ε X ∧
    ∀ v ∉ V, IsKPFinitePlaceGlobalLift hζ v c hc ρ hJ s hs ε hε e ν hν S X
  let ι := {X // X ∈ B ∧ P X}
  obtain ⟨U, aU, mU, π, hπ, hlocal, hcomp⟩ :=
    hV₀ V hV W τ D Wt τt htau μ ht B hirr horth hd
  refine ⟨ι, Subtype.val, U, aU, mU, π, hπ, fun i => ⟨i.2.2.1, i.2.2.2, hlocal i⟩, ?_, ?_⟩
  · intro Y hY hlift
    refine le_closed_sum_of_nonorthogonal horth P ?_ ?_
    · rw [hd]
      exact (le_sSup (s := {X | IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X})
        hY.2).trans (Submodule.le_topologicalClosure _)
    intro X hX hn
    obtain ⟨hx, htrans⟩ := hY.transfer (hirr X hX) hn
    refine ⟨hx, fun v hv => ?_⟩
    obtain ⟨Ut, U, at', mt, a, m, σt, σ, hiso, hrest⟩ := hlift v hv
    exact ⟨Ut, U, at', mt, a, m, σt, σ, htrans _ _ hiso, hrest⟩
  · intro f
    have H := hcomp.hasSum (exists_positive_product_test μ π hπ
      (fun i v => (hlocal i v).2)) f
    simp only [Option.elim_some, Option.elim_none, neg_neg] at H
    exact H

end Langlands.KazhdanPatterson
