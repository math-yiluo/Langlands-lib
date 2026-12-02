# Discrete decomposition of the cuspidal subspace of the canonical quotient

This module proves that the cuspidal subspace of `L²([G])` decomposes discretely under
the right translations, with finite multiplicities, together with two Hilbert-space
lemmas for working with such a decomposition.

## Two Hilbert space lemmas

`intertwining_inverse`: let `f : A → B` and `g : B → A` be mutually inverse maps between
two subspaces of a complex inner product space `E`, and let `L : E → E` preserve `A`. If
`f` satisfies the intertwining relation for `L` in the form
`(x' : E) = L x → (f x' : E) = L (f x)`, then so does `g`. The proof applies the relation
for `f` to `g y` and `L (g y) ∈ A` and uses `f (g y) = y` and `g (f x) = x`.

`eq_sum_starProjection_of_dense`: let `A` be a pairwise orthogonal family of complete
subspaces of `E` whose sum has closure `S`, let `B` be a finite subfamily, and let `y ∈ S`
have orthogonal projection zero onto every member of `A` outside `B`. Then `y` is the
sum of its orthogonal projections onto the members of `B`. Indeed
`z = y - ∑_{P ∈ B} P y` lies in `S` and is orthogonal to every member of `A`: for `P ∈ B`
the summands with `Q ≠ P` are orthogonal to `P` and `⟪P y, w⟫ = ⟪y, w⟫` for `w ∈ P`, and
for `P ∉ B` all summands are orthogonal to `P` and `⟪y, w⟫ = ⟪P y, w⟫ = 0`. The kernel of
`⟪z, ·⟫` is closed and contains the sum of `A`, hence contains `S`; so `⟪z, z⟫ = 0` and
`z = 0`.

## The discrete decomposition of the cuspidal subspace

```
theorem canonicalFullAEL2CuspidalDiscreteDecomposition (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hPD : ParabolicDynamicStatement.{0})
    (hG : IsConnectedReductive G) :
    ∃ A : Set (Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))), ...
```

Write `S = canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG` for
the cuspidal subspace of `L²([G])` and `R = canonicalL2BoundedRightAction hG` for the
right translations. The conclusion is a set `A` of subspaces of `L²([G])` such that

- every `P ∈ A` lies in `S`, is nonzero, closed and invariant under every `R(g)`, and has
  no closed invariant subspaces other than `⊥` and `P`;
- the members of `A` are pairwise orthogonal;
- the closure of the sum of the members of `A` is `S`;
- for every `P ∈ A`, only finitely many `Q ∈ A` admit a linear isometric equivalence
  `P ≃ Q` intertwining the `R(g)`.

The hypothesis `hPD : ParabolicDynamicStatement` enters because the cuspidal subspace
`canonicalFullAEL2CuspidalSubmodule` is defined with it.

**Proof.** The conclusion is that of the abstract decomposition theorem
`Langlands.Analysis.invariantSubspaceDiscreteDecomposition` for the unitary
(`inner_canonicalL2RightAction`), strongly continuous
(`continuous_canonicalL2RightAction_orbit`) representation `R` of `G(𝔸_F)` and the closed
(`isClosed_canonicalFullAEL2CuspidalSubmodule`) invariant subspace `S`. That theorem
needs, for every compactly supported continuous function `f : G(𝔸_F) → ℂ` (an element
of `C_c(G(𝔸_F), ℂ)`) together with a proof that `f` is integrable for the Haar measure
`dg = Measure.haar`, that the integrated operator `∫ f(g) R(g) dg` restricted to `S` is
compact.

On `S` this operator equals the inclusion of `S` composed with the integrated action of
the bounded right action `quotientFullAEL2CuspidalBoundedRightAction` on `S`
(`ContinuousLinearMap.integral_comp_comm` for the inclusion of `S`). The latter is
conjugate, under the linear isometric equivalence `fullAEL2CuspidalEquiv` between the
positive-torus model of the cuspidal subspace and `S`, to the integrated action
`fullAEL2CuspidalIntegratedAction` on the model
(`fullAEL2CuspidalEquiv_integratedAction`,
`quotientFullAEL2CuspidalIntegratedAction_apply`), and that operator is compact by
`groupSchemeFullAEL2CuspidalCompactness`. Compactness is preserved by composition with
bounded operators on either side.

## Source

The decomposition is Getz and Hahn, *An Introduction to Automorphic Representations*
(2024), Corollary 9.1.3 and equation (9.5), printed p. 241 (PDF p. 253), which deduce the
discrete decomposition of the cuspidal spectrum with finite multiplicities from the
compactness of the operators `R(f)` on the cuspidal subspace. Here the compactness is
`groupSchemeFullAEL2CuspidalCompactness`, and the passage from compact integrated
operators to the decomposition is the abstract theorem
`invariantSubspaceDiscreteDecomposition`. The two Hilbert-space lemmas are elementary.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
