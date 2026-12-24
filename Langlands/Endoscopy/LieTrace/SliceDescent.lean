import Langlands.Endoscopy.LieTrace.CosetDescent

/-! # A transverse slice and the recurrence for coset tests -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Set Filter
open scoped _root_.Topology
universe u v

variable {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  (Γ : Set (V ≃ₜ+ V)) (d : ℕ → V ≃ₜ+ V) (r : V → ℕ)

/-- A symmetry from `Γ` preserving the period subgroup. -/
def LevelSymmetry (M : CosetLevel V) (k : V ≃ₜ+ V) : Prop :=
  k ∈ Γ ∧ k '' (M.group : Set V) = M.group

/-- The slice patch `S` meets nearby orbits under level-preserving symmetries.
At the same level, shifts in `E` after normalization are realized modulo `M`.
The dilation `g` sends `E` to an overgroup of `M` and, after rescaling,
sends the patch into the base point and directions of lower complexity. -/
def SliceAt (z : V) (L : CosetLevel V) : Prop :=
  ∃ (M E E' : CosetLevel V) (g : V ≃ₜ+ V) (S : Set V),
    M.group ≤ L.group ∧ M.group ≤ E.group ∧ M.group ≤ E'.group ∧
    g ∈ Γ ∧ g '' (E.group : Set V) = E'.group ∧ IsCompact S ∧
    (∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry Γ M k ∧ k y ∈ S) ∧
    (∀ t ∈ E.group, ∀ᶠ n in atTop, ∀ s ∈ S, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + d (n + 1) (t + m)) ∧
    ∀ s ∈ S, (d 1).symm (g s) = z ∨
      ((d 1).symm (g s) ≠ 0 ∧ r ((d 1).symm (g s)) < r z)

/-- A criterion for descent combining escape in complexity zero, compact transverse
slices in positive complexity, and exact invariance of coset evaluations. -/
def SliceDescentStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [LocallyCompactSpace V] {I : Type v} (D : I → Module.Dual ℂ (SchwartzBruhat V))
    (Γ : Set (V ≃ₜ+ V)) (d : ℕ → V ≃ₜ+ V) (r : V → ℕ),
    (∀ n x, d (n + 1) x = d 1 (d n x)) →
    (∀ x, Tendsto (fun n => d n x) atTop (𝓝 0)) →
    (∀ g ∈ Γ, ∀ n x, d n (g x) = g (d n x)) →
    (∀ g ∈ Γ, ∀ M N : CosetLevel V, g '' (M.group : Set V) = N.group →
      ∀ x, cosetValues D M x = cosetValues D N (g x)) →
    (∀ z ≠ (0 : V), r z = 0 → ∀ L : CosetLevel V, ∃ U ∈ 𝓝 z,
      ∀ᶠ n in atTop, ∀ x, d n x ∈ U → cosetValues D L x = 0) →
    (∀ z ≠ (0 : V), 0 < r z → IsOpen {w | w ≠ 0 ∧ r w < r z}) →
    (∀ z ≠ (0 : V), 0 < r z → ∀ L : CosetLevel V, SliceAt Γ d r z L) →
    CosetDescent D d r

end Langlands.Endoscopy.LieTrace
