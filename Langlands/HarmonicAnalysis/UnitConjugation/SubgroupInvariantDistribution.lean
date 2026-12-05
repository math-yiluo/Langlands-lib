import Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution

/-!
# Distributions on an algebra invariant under conjugation by a subgroup of units

Let `A` be a topological ring and `Γ` a subgroup of its unit group `Aˣ`. This module defines the
distributions on `A` invariant under conjugation `X ↦ u X u⁻¹` by the elements `u ∈ Γ`
(`IsSubgroupConjugationInvariant`, `subgroupConjugationInvariant`) and the space of such
distributions supported in the closure of the saturation `⋃_{u ∈ Aˣ} u ω u⁻¹` of a set `ω` under
the whole unit group (`subgroupInvariantSupportedIn`). For `Γ = ⊤` these are the
conjugation-invariant distributions `IsConjugationInvariant` and Harish-Chandra's space
`J(ω) = invariantSupportedIn ω` of `Langlands.HarmonicAnalysis.UnitConjugation.InvariantDistribution`.

The case in view: `A` is a finite-dimensional semisimple algebra over a nonarchimedean local
field of characteristic zero and `Γ` contains the commutator subgroup of `Aˣ`. Then
`Γ`-invariance implies invariance under the adjoint action of the group of rational points of
the connected reductive group `SL₁(A) × Z(A)ˣ` on its Lie algebra, which in characteristic zero
is identified with `A` (the reduced-trace-zero part plus the centre). See the paired Markdown.
-/

noncomputable section

open Topology

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe v

variable {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

/-- A distribution on `A` is invariant under conjugation by the elements of a subgroup `Γ` of
`Aˣ`: `D (f ∘ Ad u) = D f` for every `u ∈ Γ` and every test function `f`
(`isSubgroupConjugationInvariant_iff`). -/
def IsSubgroupConjugationInvariant (Γ : Subgroup Aˣ) (D : Distribution A) : Prop :=
  ∀ u ∈ Γ, Distribution.pushforward (conjugationHomeomorph u) D = D

theorem isSubgroupConjugationInvariant_iff (Γ : Subgroup Aˣ) (D : Distribution A) :
    IsSubgroupConjugationInvariant Γ D ↔
      ∀ u ∈ Γ, ∀ f : SchwartzBruhat A,
        D (Hecke.TestFunction.pullback (conjugationHomeomorph u) f) = D f := by
  constructor
  · intro h u hu f
    exact congrArg (fun E : Distribution A => E f) (h u hu)
  · intro h u hu
    ext f
    exact h u hu f

/-- Invariance under a subgroup passes to every smaller subgroup. -/
theorem IsSubgroupConjugationInvariant.mono {Γ Γ' : Subgroup Aˣ} (hΓ : Γ' ≤ Γ)
    {D : Distribution A} (hD : IsSubgroupConjugationInvariant Γ D) :
    IsSubgroupConjugationInvariant Γ' D :=
  fun u hu => hD u (hΓ hu)

/-- Invariance under the whole unit group is `IsConjugationInvariant`. -/
theorem isSubgroupConjugationInvariant_top_iff (D : Distribution A) :
    IsSubgroupConjugationInvariant ⊤ D ↔ IsConjugationInvariant D :=
  ⟨fun h u => h u (Subgroup.mem_top u), fun h u _ => h u⟩

/-- A conjugation-invariant distribution is invariant under every subgroup of units. -/
theorem IsConjugationInvariant.isSubgroupConjugationInvariant {D : Distribution A}
    (hD : IsConjugationInvariant D) (Γ : Subgroup Aˣ) : IsSubgroupConjugationInvariant Γ D :=
  fun u _ => hD u

/-- The distributions on `A` invariant under conjugation by `Γ`, as a complex subspace. -/
def subgroupConjugationInvariant (Γ : Subgroup Aˣ) : Submodule ℂ (Distribution A) where
  carrier := {D | IsSubgroupConjugationInvariant Γ D}
  zero_mem' u _ := map_zero _
  add_mem' {D E} hD hE u hu := by
    change Distribution.pushforward (conjugationHomeomorph u) (D + E) = D + E
    rw [map_add, hD u hu, hE u hu]
  smul_mem' c D hD u hu := by
    change Distribution.pushforward (conjugationHomeomorph u) (c • D) = c • D
    rw [map_smul, hD u hu]

@[simp]
theorem mem_subgroupConjugationInvariant_iff (Γ : Subgroup Aˣ) (D : Distribution A) :
    D ∈ subgroupConjugationInvariant Γ ↔ IsSubgroupConjugationInvariant Γ D := Iff.rfl

theorem conjugationInvariant_le_subgroupConjugationInvariant (Γ : Subgroup Aˣ) :
    (conjugationInvariant : Submodule ℂ (Distribution A)) ≤ subgroupConjugationInvariant Γ :=
  fun _ hD => IsConjugationInvariant.isSubgroupConjugationInvariant hD Γ

/-- The `Γ`-invariant distributions on `A` supported in the closure of the saturation
`⋃_{u ∈ Aˣ} u ω u⁻¹` of `ω` under the whole unit group. For `Γ = ⊤` this is Harish-Chandra's
`J(ω)` (`subgroupInvariantSupportedIn_top`). -/
def subgroupInvariantSupportedIn (Γ : Subgroup Aˣ) (ω : Set A) : Submodule ℂ (Distribution A) :=
  subgroupConjugationInvariant Γ ⊓ Distribution.supportedOn (closure (conjugationSaturation ω))

theorem mem_subgroupInvariantSupportedIn_iff (Γ : Subgroup Aˣ) (ω : Set A) (D : Distribution A) :
    D ∈ subgroupInvariantSupportedIn Γ ω ↔
      IsSubgroupConjugationInvariant Γ D ∧
        ∀ f : SchwartzBruhat A, (∀ Y ∈ closure (conjugationSaturation ω), f Y = 0) →
          D f = 0 :=
  Iff.rfl

theorem subgroupInvariantSupportedIn_mono {Γ Γ' : Subgroup Aˣ} (hΓ : Γ' ≤ Γ) {ω ω' : Set A}
    (hω : ω ⊆ ω') : subgroupInvariantSupportedIn Γ ω ≤ subgroupInvariantSupportedIn Γ' ω' :=
  inf_le_inf (fun _ hD => IsSubgroupConjugationInvariant.mono hΓ hD)
    (Distribution.supportedOn_mono (closure_mono (conjugationSaturation_mono hω)))

theorem subgroupInvariantSupportedIn_top (ω : Set A) :
    subgroupInvariantSupportedIn (⊤ : Subgroup Aˣ) ω = invariantSupportedIn ω := by
  ext D
  rw [mem_subgroupInvariantSupportedIn_iff, mem_invariantSupportedIn_iff,
    isSubgroupConjugationInvariant_top_iff]

theorem invariantSupportedIn_le_subgroupInvariantSupportedIn (Γ : Subgroup Aˣ) (ω : Set A) :
    invariantSupportedIn ω ≤ subgroupInvariantSupportedIn Γ ω := by
  rw [← subgroupInvariantSupportedIn_top]
  exact subgroupInvariantSupportedIn_mono le_top subset_rfl

end Langlands.HarmonicAnalysis.UnitConjugation
