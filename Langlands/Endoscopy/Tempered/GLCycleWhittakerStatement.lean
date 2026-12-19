import Langlands.Endoscopy.Tempered.CycleDescentStatement
import Langlands.Endoscopy.PinnedTwist

/-!
# Whittaker data on twisted cyclic products of general linear groups

For a group `H` with an endomorphism `θ`, the twisted cyclic product of
`Langlands.Endoscopy.Tempered.CycleDescentStatement` is `H^{m+1}` with the shift
`cycleShift θ m : (g₀, …, gₘ) ↦ (g₁, …, gₘ, θ g₀)`, or with the shift
`kmswShift θ m` of Kaletha–Mínguez–Shin–White, which is the same shift read in the
reversed order of the factors.  A Whittaker datum `(N, χ)` of `H` gives the product
datum `(N^{m+1}, χ ⊠ ⋯ ⊠ χ)` of `H^{m+1}`.

The statement `GLCycleWhittakerStatement` records the normalization of Whittaker data
needed for Whittaker-normalized transfer factors on such products:

* for any group, the product datum is stable under either shift exactly when `(N, χ)`
  is stable under `θ`, and it is always stable under the reversal of the factors;
* for `H = GL(n, E)`, with `σ` an involution of `E` over `F` and `ψ` a `σ`-invariant
  additive character of `E`, the standard datum `(Uₙ(E), ψ(u₁₂ + ⋯ + u_{n-1,n}))` is
  stable under the identity, under the entrywise conjugation `σ`, and under the pinned
  inverse transpose composed with `σ` (`glTwist`), and so is its product datum under
  the two shifts and the reversal;
* the character `ψ ∘ Tr_{E/F}` attached to a nontrivial unitary character `ψ` of a
  topological field `F` gives such a datum for every finite separable `E/F`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open BaseChange GeneralLinear Whittaker HarmonicAnalysis

universe u v w

section Generic

variable {H : Type u} [Group H]

/-- `η` preserves the pair `(N, χ)`: `η⁻¹(N) = N`, and `χ (η u) = χ u` for every
`u ∈ N` with `η u ∈ N`.  For a Whittaker datum this is stability under `η`. -/
def PreservesCharacter (η : H →* H) (N : Subgroup H) (χ : N →* ℂˣ) : Prop :=
  N.comap η = N ∧ ∀ (u : N) (hu : η u ∈ N), χ ⟨η u, hu⟩ = χ u

/-- The product subgroup `N^{m+1}` of `H^{m+1}`. -/
abbrev cycleSubgroup (N : Subgroup H) (m : ℕ) : Subgroup (Fin (m + 1) → H) :=
  Subgroup.pi Set.univ fun _ => N

/-- The `i`-th coordinate of `N^{m+1}`. -/
def cycleSubgroupEval (N : Subgroup H) (m : ℕ) (i : Fin (m + 1)) :
    cycleSubgroup N m →* N where
  toFun u := ⟨u.val i, u.prop i (Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The product character `(u₀, …, uₘ) ↦ χ u₀ ⋯ χ uₘ` of `N^{m+1}`. -/
def cycleCharacter (N : Subgroup H) (m : ℕ) (χ : N →* ℂˣ) : cycleSubgroup N m →* ℂˣ :=
  ∏ i, χ.comp (cycleSubgroupEval N m i)

/-- The reversal `(g₀, …, gₘ) ↦ (gₘ, …, g₀)` of the factors of `H^{m+1}`. -/
def cycleReverse (m : ℕ) : (Fin (m + 1) → H) →* (Fin (m + 1) → H) where
  toFun g := g ∘ Fin.rev
  map_one' := rfl
  map_mul' _ _ := rfl

end Generic

/-- Stability of Whittaker data on twisted cyclic products.

1. For a group `H` with an endomorphism `θ`, a subgroup `N` with a character `χ`, and
   `m : ℕ`, the product datum `(N^{m+1}, χ^{⊠(m+1)})` is preserved by `cycleShift θ m`
   if and only if `(N, χ)` is preserved by `θ`; the same holds for `kmswShift θ m`; and
   the product datum is preserved by the reversal `cycleReverse m`.
2. For fields `F ⊆ E` (through `Algebra F E`), an `F`-automorphism `σ` of `E` with
   `σ ∘ σ = id`, `n m : ℕ`, and an additive character `ψ : E → ℂ` with `ψ ∘ σ = ψ`, each
   `θ` among the identity, the entrywise automorphism `entrywiseAut σ n`, and the
   pinned twist `glTwist σ n hσ` of `GL(n, E)` preserves the standard datum
   `(upperUnipotent n E, entrywiseCharacter ψ n)`, and its product datum is preserved
   by `cycleShift θ m`, `kmswShift θ m` and `cycleReverse m`.
3. For a topological field `F`, a finite separable extension `E` with its module
   topology, a nontrivial unitary character `ψ` of `F`, and `σ`, `θ` as in 2, the same
   holds for the datum `(upperUnipotent (n + 1) E, standardCharacter ψ.tracePullback n)`
   attached to `ψ ∘ Tr_{E/F}`, with no further hypothesis on `ψ`. -/
def GLCycleWhittakerStatement : Prop :=
  (∀ (H : Type u) [Group H] (θ : H →* H) (N : Subgroup H) (χ : N →* ℂˣ) (m : ℕ),
      (PreservesCharacter (cycleShift θ m) (cycleSubgroup N m) (cycleCharacter N m χ) ↔
        PreservesCharacter θ N χ) ∧
      (PreservesCharacter (kmswShift θ m) (cycleSubgroup N m) (cycleCharacter N m χ) ↔
        PreservesCharacter θ N χ) ∧
      PreservesCharacter (cycleReverse m) (cycleSubgroup N m) (cycleCharacter N m χ)) ∧
  (∀ (F : Type v) (E : Type w) [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)
      (hσ : σ * σ = 1) (n m : ℕ) (ψ : AddChar E ℂ), (∀ x, ψ (σ x) = ψ x) →
      ∀ θ ∈ ({MonoidHom.id (GeneralLinear n E), (entrywiseAut σ n).toMonoidHom,
          (glTwist σ n hσ).toMonoidHom} : Set (GeneralLinear n E →* GeneralLinear n E)),
        PreservesCharacter θ (upperUnipotent n E) (entrywiseCharacter ψ n) ∧
        PreservesCharacter (cycleShift θ m) (cycleSubgroup (upperUnipotent n E) m)
          (cycleCharacter (upperUnipotent n E) m (entrywiseCharacter ψ n)) ∧
        PreservesCharacter (kmswShift θ m) (cycleSubgroup (upperUnipotent n E) m)
          (cycleCharacter (upperUnipotent n E) m (entrywiseCharacter ψ n)) ∧
        PreservesCharacter (cycleReverse m) (cycleSubgroup (upperUnipotent n E) m)
          (cycleCharacter (upperUnipotent n E) m (entrywiseCharacter ψ n))) ∧
  (∀ (F : Type v) (E : Type w) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
      [Algebra.IsSeparable F E] [TopologicalSpace F] [TopologicalSpace E]
      [IsTopologicalRing F] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      (n m : ℕ) (ψ : UnitaryAdditiveCharacter F),
      ∀ θ ∈ ({MonoidHom.id (GeneralLinear (n + 1) E), (entrywiseAut σ (n + 1)).toMonoidHom,
          (glTwist σ (n + 1) hσ).toMonoidHom} :
            Set (GeneralLinear (n + 1) E →* GeneralLinear (n + 1) E)),
        PreservesCharacter θ (upperUnipotent (n + 1) E)
            (standardCharacter ψ.tracePullback n) ∧
        PreservesCharacter (cycleShift θ m) (cycleSubgroup (upperUnipotent (n + 1) E) m)
          (cycleCharacter (upperUnipotent (n + 1) E) m
            (standardCharacter ψ.tracePullback n)) ∧
        PreservesCharacter (kmswShift θ m) (cycleSubgroup (upperUnipotent (n + 1) E) m)
          (cycleCharacter (upperUnipotent (n + 1) E) m
            (standardCharacter ψ.tracePullback n)) ∧
        PreservesCharacter (cycleReverse m) (cycleSubgroup (upperUnipotent (n + 1) E) m)
          (cycleCharacter (upperUnipotent (n + 1) E) m
            (standardCharacter ψ.tracePullback n)))

end Langlands.Endoscopy.Tempered
