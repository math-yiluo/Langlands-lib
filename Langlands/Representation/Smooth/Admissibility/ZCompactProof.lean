import Langlands.Representation.Smooth.Admissibility.ZCompactStatement
import Langlands.Representation.Smooth.Admissibility.CofinalProof
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! # Admissibility from compact support of averaged vector orbits -/

namespace Langlands.ZCompact

open Compact _root_.Topology

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V]

/-- A single compact open subgroup of invertible pro-order supplies such subgroups
in every identity neighborhood of a locally profinite group. -/
theorem exists_subgroup_in [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (H : OpenSubgroup G) (hc : IsCompact (H : Set G)) (ha : InvertibleProOrder k H.toSubgroup)
    (W : Set G) (hw : W ∈ 𝓝 (1 : G)) :
    ∃ J : OpenSubgroup G, (J : Set G) ⊆ W ∧ IsCompact (J : Set G) ∧
      InvertibleProOrder k J.toSubgroup := by
  obtain ⟨J, hj, hjw⟩ := (Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib |>.2 _ (Filter.inter_mem hw H.mem_nhds_one)
  have hle : J.toSubgroup ≤ H.toSubgroup := fun _ hx => (hjw hx).2
  have : CompactSpace H.toSubgroup := isCompact_iff_compactSpace.mp hc
  have h := ha.subgroup (J.toSubgroup.subgroupOf H.toSubgroup)
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe hle
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.mp hj
  have : CompactSpace (J.toSubgroup.subgroupOf H.toSubgroup) := e.symm.toHomeomorph.compactSpace
  exact ⟨J, fun _ hx => (hjw hx).1, hj, h.of_continuousMulEquiv e⟩

variable (ρ : Representation k G V) (hρ : IsSmooth ρ)

/-- Central elements act by intertwiners, hence commute with the normalized average. -/
theorem average_central (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (J : Subgroup G) (hc : IsCompact (J : Set G)) (ha : InvertibleProOrder k J)
    (z : Z) (x : V) : normalizedAverage ρ hρ J hc ha (ρ z x) =
      ρ z (normalizedAverage ρ hρ J hc ha x) := by
  let f : ρ.IntertwiningMap ρ :=
    { toLinearMap := ρ z
      isIntertwining' := fun g =>
        (commute_action ρ Z hZ ⟨ρ z, mem_centralImage ρ Z z⟩ g).eq }
  exact (normalizedAverage_natural ρ hρ ρ hρ J hc ha f x).symm

/-- A compactly supported averaged generating orbit modulo `Z` gives finite generation
of the fixed space over the image of the group algebra of `Z`. -/
theorem fg_fixed_of_average (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (J : Subgroup G) (hc : IsCompact (J : Set G)) (ha : InvertibleProOrder k J)
    (v : V) (hv : Submodule.span k (Set.range fun g : G => ρ g v) = ⊤)
    (hs : BoundedMod Z (fun g => normalizedAverage ρ hρ J hc ha (ρ g v))) :
    (fixed ρ Z hZ J).FG :=
  fg_fixed_of_bounded ρ Z hZ J _ (normalizedAverage_range ρ hρ J hc ha)
    (average_central ρ hρ Z hZ J hc ha) v (hρ v) hv hs

/-- The local dimension bound. There is no requirement that `J` fix the generator. -/
theorem finite_fixed_of_average (hi : ρ.IsIrreducible) (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) (hfg : AlmostFG Z)
    (J : Subgroup G) (hc : IsCompact (J : Set G)) (ha : InvertibleProOrder k J)
    (v : V) (hv : Submodule.span k (Set.range fun g : G => ρ g v) = ⊤)
    (hs : BoundedMod Z (fun g => normalizedAverage ρ hρ J hc ha (ρ g v))) :
    FiniteDimensional k (fixedVectors ρ J) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  exact finite_fixed_of_fg ρ Z hi hZ (finiteType_of_almostFG ρ Z hi hZ hfg (hρ x) hx) J
    (fg_fixed_of_average ρ hρ Z hZ J hc ha v hv hs)

/-- It suffices that each vector admit the support bound at levels cofinal among
open subgroups, allowing the choice of level to depend on the vector. -/
theorem isAdmissible (hi : ρ.IsIrreducible) (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (hfg : AlmostFG Z)
    (hs : ∀ v : V, ∀ U : OpenSubgroup G, ∃ J : OpenSubgroup G, J ≤ U ∧
      ∃ (hc : IsCompact (J : Set G)) (ha : InvertibleProOrder k J.toSubgroup),
        BoundedMod Z (fun g => normalizedAverage ρ hρ J.toSubgroup hc ha (ρ g v))) :
    IsAdmissible ρ := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨hρ, fun U => ?_⟩
  obtain ⟨J, hle, hc, ha, h⟩ := hs v U
  have := finite_fixed_of_average ρ hρ hi Z hZ hfg J.toSubgroup hc ha v
    (span_range_orbit_eq_top hi hv) h
  exact finite_fixedVectors_of_le (ρ := ρ) (show J.toSubgroup ≤ U.toSubgroup from hle)

/-- Henniart–Vignéras, Proposition 3.8, using one level of invertible pro-order. -/
theorem isAdmissible_of_isZCompact [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (hi : ρ.IsIrreducible) (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) (hfg : AlmostFG Z)
    (hb : ∃ H : OpenSubgroup G, IsCompact (H : Set G) ∧ InvertibleProOrder k H.toSubgroup)
    (hs : IsZCompact ρ hρ Z) : IsAdmissible ρ := by
  obtain ⟨H, hc, ha⟩ := hb
  obtain ⟨W, hw, hs⟩ := hs
  apply isAdmissible ρ hρ hi Z hZ hfg
  intro v U
  obtain ⟨J, hj, hjc, hja⟩ := exists_subgroup_in H hc ha _ (Filter.inter_mem hw U.mem_nhds_one)
  exact ⟨J, fun _ hx => (hj hx).2, hjc, hja, hs J (fun _ hx => (hj hx).1) hjc hja v⟩

theorem zCompactAdmissibility : ZCompactAdmissibilityStatement := by
  intro k _ G _ _ _ _ _ _ V _ _ ρ hρ hi Z hZ _ hfg
  exact ⟨fun J => finite_fixed_of_average ρ hρ hi Z hZ hfg J.toSubgroup,
    isAdmissible_of_isZCompact ρ hρ hi Z hZ hfg⟩

end Langlands.ZCompact
