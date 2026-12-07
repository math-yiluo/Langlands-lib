import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPoint
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.RefinementInversions

/-!
# Reducing tempered holomorphy to the blocks of product presentations

Mœglin–Waldspurger (1989), §I.1 (2), p. 607, and §I.11, p. 641, for `F = ℝ` and `F = ℂ`.
If every irreducible admissible tempered block is a product `δ_1[0] × ⋯ × δ_r[0]` of
irreducible admissible blocks with a property `Q`, then holomorphy and nonvanishing of the
normalized operators on the closed cone for families of `Q`-blocks, together with the
pointwise compatibility of the normalized operators with induction in stages, give the same
for tempered blocks. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Geometric

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F]

/-- MW §I.1 (2) for the archimedean data `S` of `F`, restricted to blocks with the property
`Q`: for irreducible admissible blocks `π_i` with `Q (π_i)` and `Re(s_i - s_j) ≥ 0` on
`inv(σ)`, `N(σ, π, ·)` for `ψ_a` is holomorphic at `s` and its values there are nonzero. -/
def TemperedHolomorphyForBlocks (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (Q : (n : ℕ) → Block F n → Prop) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ Q (B.size i) (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt S a σ π s ∧
          ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0

/-- Every irreducible admissible tempered block `π` of `GL_n(F)` (tempered for the archimedean
data `S`) is isomorphic to a product `δ_1[0] × ⋯ × δ_r[0]` of irreducible admissible blocks
`δ_j` with the property `Q`: `IsProductPresentation π C δ 0` for a shape `C` of `n`. -/
def TemperedProductPresentationsBy (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (Q : (n : ℕ) → Block F n → Prop) : Prop :=
  ∀ (n : ℕ) (π : Block F n), π.IsIrreducibleAdmissible → IsTemperedBlock S π →
    ∃ (C : BlockShape n) (δ : Blocks F C),
      (∀ j, (δ j).IsIrreducibleAdmissible ∧ Q (C.size j) (δ j)) ∧
        IsProductPresentation π C δ (fun _ => 0)

/-- The flattened blocks of a refinement inherit the closed cone: if `Re(s_i - s_j) ≥ 0` on
the inversions of `σ`, then `Re(s_{i(k)} - s_{i(l)}) ≥ 0` for every inversion `(k, l)` of the
refined permutation, where `i(k)` is the outer block of the flattened block `k`. -/
theorem refinedPermutation_outer_re_nonneg {N : ℕ} (B : BlockShape N) (C : BlockRefinement B)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) :
    ∀ kl ∈ permutationInversions (B.flatten C).length (refinedPermutation B C σ),
      0 ≤ (s ((B.flattenBlockEquiv C).symm kl.1).1 -
        s ((B.flattenBlockEquiv C).symm kl.2).1).re := by
  intro kl hkl
  let e := B.flattenBlockEquiv C
  have hcoarse := (mem_refinedPermutationInversions_iff B C σ
      (e.symm kl.1) (e.symm kl.2)).mp (by
    change (e (e.symm kl.1), e (e.symm kl.2)) ∈ _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hkl)
  exact hs _ hcoarse

/-- MW §I.1 (2) for tempered blocks from three inputs: the pointwise compatibility of the
normalized operators with induction in stages (`RefinedIntertwiningAtPointFor`), product
presentations `π ≅ δ_1[0] × ⋯ × δ_r[0]` of the irreducible admissible tempered blocks by
irreducible admissible blocks with a property `Q`, and holomorphy and nonvanishing on the
closed cone for families of such blocks. -/
theorem temperedHolomorphyFor_of_refinedIntertwining (S : ParameterSystem F)
    (Q : (n : ℕ) → Block F n → Prop) (hR : RefinedIntertwiningAtPointFor F S)
    (hP : TemperedProductPresentationsBy F S Q) (hD : TemperedHolomorphyForBlocks F S Q) :
    TemperedHolomorphyFor F S := by
  intro a N B π hπ σ s hs
  have hex : ∀ i, ∃ (C : BlockShape (B.size i)) (δ : Blocks F C),
      (∀ j, (δ j).IsIrreducibleAdmissible ∧ Q (C.size j) (δ j)) ∧
        IsProductPresentation (π i) C δ (fun _ => 0) :=
    fun i => hP _ (π i) (hπ i).1 (hπ i).2
  choose C δ hδ hpres using hex
  have key := hR a N B π C δ (fun _ _ => 0) (fun i => (hπ i).1) (fun i j => (hδ i j).1)
    (fun i => hpres i) σ s
  have hDflat := hD a _ (B.flatten C)
    (fun j => δ ((B.flattenBlockEquiv C).symm j).1 ((B.flattenBlockEquiv C).symm j).2)
    (fun j => hδ ((B.flattenBlockEquiv C).symm j).1 ((B.flattenBlockEquiv C).symm j).2)
    (refinedPermutation B C σ)
    (fun j => s ((B.flattenBlockEquiv C).symm j).1 + (((0 : ℝ) : ℝ) : ℂ))
    (by
      intro kl hkl
      simpa using refinedPermutation_outer_re_nonneg B C σ s hs kl hkl)
  obtain ⟨hhol, hval⟩ := key hDflat.1
  refine ⟨hhol, fun A hA hA0 => ?_⟩
  obtain ⟨P', hP', hreg⟩ := hDflat.1
  obtain ⟨T₁, T₂, -, hT₁, -, -, hcomm⟩ := hval A (P'.value _) hA ⟨P', hP', hreg, rfl⟩
  apply hDflat.2 (P'.value _) ⟨P', hP', hreg, rfl⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro g
  obtain ⟨f, rfl⟩ := hT₁.2 g
  rw [hcomm f, hA0]
  simp

end Langlands.NormalizedIntertwining.Archimedean
