import Langlands.Representation.Smooth.SmallRealizationProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! # Small realizations of admissible smooth representations -/

noncomputable section

namespace Langlands

open Topology

universe uG uV uW

/-- The finite-dimensional fixed spaces for a countable cofinal family of open
subgroups span an admissible representation. It can therefore be realized with a
carrier in any prescribed universe. -/
theorem exists_admissible_smoothRep_equiv_of_firstCountable
    {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [FirstCountableTopology G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) :
    ∃ B : SmoothRep.{0, uG, uW} ℂ G, B.IsAdmissible ∧ Nonempty (ρ.Equiv B.representation) := by
  classical
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose K hK using fun n => NonarchimedeanGroup.is_nonarchimedean (U n) (hU.mem n)
  let W (n : ℕ) := fixedVectors ρ (K n).toSubgroup
  have (n : ℕ) : FiniteDimensional ℂ (W n) := hρ.2 (K n)
  let b (n : ℕ) := Module.finBasis ℂ (W n)
  let S : Set V := ⋃ n, Set.range fun i => (b n i : V)
  have hcount : S.Countable := Set.countable_iUnion fun _ => Set.countable_range _
  have hspan : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨L, hx⟩ := hρ.1 x
    obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.mp L.mem_nhds_one
    have hxW : x ∈ W n := fun g => hx ⟨g, hn (hK n g.2)⟩
    have hmap : W n ≤ Submodule.span ℂ S := by
      calc
        W n = (Submodule.span ℂ (Set.range (b n))).map (W n).subtype := by
          rw [Module.Basis.span_eq, Submodule.map_subtype_top]
        _ ≤ Submodule.span ℂ S := by
          rw [Submodule.map_span, ← Set.range_comp]
          apply Submodule.span_mono
          change Set.range (fun i => (b n i : V)) ⊆ ⋃ j, Set.range (fun i => (b j i : V))
          exact Set.subset_iUnion (fun j => Set.range fun i => (b j i : V)) n
    exact hmap hxW
  obtain ⟨I, hI, hIspan, hlin⟩ := exists_linearIndependent ℂ S
  have : Countable I := (hcount.mono hI).to_subtype
  let basis : Module.Basis I ℂ V :=
    Module.Basis.mk hlin (le_of_eq (by rw [Subtype.range_coe, hIspan, hspan]))
  let e : V ≃ₗ[ℂ] (Shrink.{uW} I →₀ ℂ) :=
    basis.repr.trans (Finsupp.domLCongr (equivShrink.{uW} I))
  let eρ := transportRepresentationEquiv ρ e
  let hB := isAdmissible_of_equiv eρ hρ
  exact ⟨SmoothRep.of (transportRepresentation ρ e) hB.1, hB, ⟨eρ⟩⟩

end Langlands
