import Langlands.Endoscopy.GenericIntertwining.LeviCoordinates

/-! # Central coordinates from root elements and Levi minimality -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight
open scoped Classical

variable {G : Type*} [Group G] {kind : Kind} {n : ℕ} {k : Type*} [Field k]
    {U : Frame kind n k G} {L : Levi kind n} {T M : Subgroup G}

/-- On the split center of the small Levi, every nonzero matrix entry
joins two defining weights equal on the same coroot hyperplane. -/
def RootSupport (U : Frame kind n k G) (L : Levi kind n) (g : G) : Prop :=
  ∃ r ∈ positive kind n, ∀ x ∈ L.splitCenter, dotProduct r x = 0 →
    ∀ i j, U.read g i j ≠ 0 → exponent kind x i = exponent kind x j

private theorem commutes_of_support {g : G} {x : Lattice n}
    (h : ∀ i j, U.read g i j ≠ 0 → exponent kind x i = exponent kind x j) (s : kˣ) :
    U.read g * torus kind k x s = torus kind k x s * U.read g := by
  ext i j
  rw [torus, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : U.read g i j = 0
  · rw [he, zero_mul, mul_zero]
  rw [h i j he, mul_comm]

variable [TopologicalSpace G] {η : Type*} {std : η → Parabolic G}

/-- Matrix and Levi hypotheses for a larger Levi. Individual centralizers
in it are Levis above the small one, and their intersection is the small Levi. -/
structure SplitLevis (std : η → Parabolic G) (M T : Subgroup G)
    (U : Frame kind n k G) (L : Levi kind n) : Prop where
  generated : T ≤ M ⊔ Subgroup.closure {g | g ∈ T ∧ RootSupport U L g}
  joint : ∀ g ∈ T, (∀ x ∈ L.splitCenter, ∀ s : kˣ,
    U.read g * torus kind k x s = torus kind k x s * U.read g) → g ∈ M
  individual : ∀ x ∈ L.splitCenter, ∃ B ∈ levisContaining std M, ∀ g,
    g ∈ B ↔ g ∈ T ∧ ∀ s : kˣ, U.read g * torus kind k x s = torus kind k x s * U.read g

namespace SplitLevis

theorem root_element (h : SplitLevis std M T U L) (ht : IsRootLevi std M T) :
    ∃ g ∈ T, g ∉ M ∧ RootSupport U L g := by
  by_contra! he
  have hle : Subgroup.closure {g | g ∈ T ∧ RootSupport U L g} ≤ M := by
    rw [Subgroup.closure_le]
    exact fun g hg => Classical.byContradiction fun hn => he g hg.1 hn hg.2
  exact ht.2.1 (le_antisymm (h.generated.trans (sup_le le_rfl hle)) ht.1.1)

theorem coordinate (h : SplitLevis std M T U L) (ht : IsRootLevi std M T) :
    ∃ α, CentralCoordinate U L T α := by
  obtain ⟨g, hg, hn, r, hr, hs⟩ := h.root_element ht
  refine ⟨restrict L r, Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩, ?_⟩
  · intro hz
    apply hn (h.joint g hg ?_)
    intro x hx
    have h₀ : dotProduct r x = 0 := (restrict_eval r x hx).symm.trans (congrFun hz x)
    exact commutes_of_support (hs x hx h₀)
  · intro x hx h₀
    rw [restrict_eval r x hx] at h₀
    obtain ⟨B, hB, hb⟩ := h.individual x hx
    have hgB : g ∈ B := (hb g).mpr ⟨hg, commutes_of_support (hs x hx h₀)⟩
    have he : B = T := (ht.2.2 B hB (fun t h => ((hb t).mp h).1)).resolve_left
      (fun e => hn (e ▸ hgB))
    exact fun t h => ((hb t).mp (he.symm ▸ h)).2

end SplitLevis
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
