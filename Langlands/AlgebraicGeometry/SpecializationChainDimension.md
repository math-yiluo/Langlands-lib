# Specialization chains and topological Krull dimension

This module proves two lower bounds for Mathlib's `topologicalKrullDim` by strict chains of
specializations, and the fact that a locally quasi-finite morphism of schemes identifies no
two distinct points one of which specializes to the other. It contains no `sorry` and no new
axioms.

## Mathematical content

**Chains bound the dimension.** Let `X` be a `T₀` space and `x 0, x 1, …, x m` points of `X`
with `x (i + 1) ⤳ x i` (each point specializes to the previous one, that is, `x i` lies in the
closure of `x (i + 1)`) and `x (i + 1) ≠ x i`. Then `m ≤ topologicalKrullDim X`. Indeed the
closures `closure {x m} ⊋ ⋯ ⊋ closure {x 0}` are irreducible closed sets; each inclusion
holds by specialization and is strict, since equal closures would make `x i` and `x (i + 1)`
specialize to each other, and in a `T₀` space this forces them to be equal. So they form a
chain of length `m` in the poset of irreducible closed subsets, whose Krull dimension is
`topologicalKrullDim X` by definition.

The same holds for a subset `s ⊆ X` with the subspace topology when all `x i` lie in `s`:
specialization in `s` is specialization in `X`, because the inclusion is inducing.

**No specialization inside fibres.** If `f : Y ⟶ Z` is a locally quasi-finite morphism of
schemes and `a ⤳ b` are points with `f a = f b`, then `a = b`. The fibre of `f` over `f b` is
discrete (Mathlib's `Scheme.Hom.isDiscrete_preimage_singleton`), and in a discrete subspace a
point specializes only to itself.

These are standard facts of general topology and of the theory of quasi-finite morphisms;
they are stated here in the form used to bound the dimension of the image of a group
homomorphism in `NeronIsogenyFactorImageDimensionProof`.

## Declarations

Namespace `Langlands.AlgebraicGeometry.SpecializationChain`.

- `le_topologicalKrullDim_of_chain x hspec hne`: for `x : Fin (m + 1) → X` in a `T₀` space
  with `x i.succ ⤳ x i.castSucc` and `x i.succ ≠ x i.castSucc` for all `i : Fin m`,
  `(m : WithBot ℕ∞) ≤ topologicalKrullDim X`.
- `le_topologicalKrullDim_subset_of_chain x hx hspec hne`: the same with all `x i ∈ s`,
  concluding `(m : WithBot ℕ∞) ≤ topologicalKrullDim s`.
- `eq_of_specializes_of_apply_eq f hab h`: for `f : Y ⟶ Z` with `[LocallyQuasiFinite f]`,
  `a ⤳ b` and `f a = f b`, `a = b`.

## Proofs

`le_topologicalKrullDim_of_chain` applies `Order.le_krullDim_iff` to the `LTSeries` of
irreducible closed sets `closure {x i}`. Each step `closure {x i.castSucc} < closure
{x i.succ}` is `lt_of_le_of_ne`: the inclusion is `specializes_iff_closure_subset`; if the
two closures were equal, the reverse inclusion gives `x i.castSucc ⤳ x i.succ`, and
`Specializes.antisymm` (a `T₀` property) contradicts `hne`.

`le_topologicalKrullDim_subset_of_chain` applies the first lemma to the points `⟨x i, hx i⟩`
of `s`, transferring specialization by `IsInducing.subtypeVal.specializes_iff`.

`eq_of_specializes_of_apply_eq` is `IsDiscrete.eq_of_specializes` applied to the discrete
fibre `f.isDiscrete_preimage_singleton (f b)`, which contains `a` and `b`.
