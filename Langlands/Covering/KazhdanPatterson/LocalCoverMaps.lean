import Langlands.Covering.KazhdanPatterson.SplittingGerms

/-! # Open maps into local covers and powers in covering topologies -/

namespace Langlands.KazhdanPatterson

open Filter Set Topology
open scoped Topology

/-- Finite products preserve the local power-neighborhood property. -/
theorem PowerMapOpenAtOne.pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, Monoid (G i)]
    [∀ i, TopologicalSpace (G i)] {e : ℕ} (h : ∀ i, PowerMapOpenAtOne (G i) e) :
    PowerMapOpenAtOne (∀ i, G i) e := by
  change Filter.map (Pi.map fun i (g : G i) => g ^ e) (𝓝 (1 : ∀ i, G i)) = 𝓝 1
  simp only [nhds_pi, Pi.one_apply, Filter.map_piMap_pi_finite]
  exact congrArg Filter.pi (funext h)

/-- The identity chart transports the local power-neighborhood property to the cover. -/
theorem LocalSplitData.powerMapOpenAtOne {E G : Type*} [Group E] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {π : E →* G} (D : LocalSplitData π) {e : ℕ}
    (h : PowerMapOpenAtOne G e) : @PowerMapOpenAtOne E _ D.topology e := by
  unfold PowerMapOpenAtOne
  rw [D.nhds_one_eq_map_lift, Filter.map_map]
  have hpow : (fun x : E => x ^ e) ∘ D.lift = D.lift ∘ (fun u : D.base => u ^ e) :=
    funext fun u => (D.lift.map_pow u e).symm
  rw [hpow, ← Filter.map_map, h.openSubgroup D.base]

/-- A continuous lift through a locally injective map is open if its composite is open. -/
theorem isOpenMap_of_locallyInjective_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {p : Y → Z} (hf : Continuous f) (hp : Continuous p)
    (hinj : IsLocallyInjective p) (hcomp : IsOpenMap (p ∘ f)) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hxV, hVinj⟩ := hinj (f x)
  let W := U ∩ f ⁻¹' V
  have hW : IsOpen W := hU.inter (hV.preimage hf)
  have hS : IsOpen (V ∩ p ⁻¹' ((p ∘ f) '' W)) := hV.inter ((hcomp W hW).preimage hp)
  refine mem_of_superset (hS.mem_nhds ⟨hxV, ⟨x, ⟨hx, hxV⟩, rfl⟩⟩) ?_
  rintro y ⟨hy, z, hz, hz'⟩
  exact ⟨z, hz.1, hVinj hz.2 hy hz'⟩

end Langlands.KazhdanPatterson
