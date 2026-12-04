# Classical and unitary cuspidal isomorphism classes

This module proves `GroupSchemeCanonicalClassicalCuspidalClassBijectionStatement`:

```
theorem groupSchemeCanonicalClassicalCuspidalClassBijection :
    GroupSchemeCanonicalClassicalCuspidalClassBijectionStatement
```

This is the class bijection in the last sentence of Getz–Hahn, Theorem 9.7.3, for the
canonical split-centre quotient \([G]=A_G G(F)\backslash G(\mathbb A_F)\) of a connected
reductive group over a number field. Throughout, `E` is \(L^2([G])\), `R` its right
action, `S` the cuspidal subspace, `Fn` the subspace of vectors that are
\(K_\infty\)-finite and fixed by an open subgroup of \(G(\mathbb A_F^\infty)\), `SM` the
smooth vectors of the archimedean action `π`, and `C` the \(L^2\) image of the
descending classical cusp forms, as in the statement. A Hilbert occurrence is an
irreducible closed invariant subspace of `E` contained in `S`. An algebraic occurrence
is a nonzero subspace of `C` that is stable under \(K_\infty\), \(G(\mathbb A_F^\infty)\)
and the real Lie derivatives and has no other stable subspaces than `0` and itself.

The proof uses the following Library theorems: `groupSchemePositiveCuspidalFormMemLp`
(boundedness and square integrability on the positive-torus quotient),
`groupSchemeCanonicalClassicalCuspidalDensity` (`C` is dense in `S`),
`groupSchemeCanonicalCuspidalFiniteVectorComparison` (on a finite orthogonal sum of
Hilbert occurrences, a vector lies in `C` exactly when it lies in `Fn`),
`canonicalFullAEL2CuspidalDiscreteDecomposition`,
`groupSchemeCanonicalCuspidalAlgebraicDecomposition`, `adelicL2FiniteVectorSmoothness`,
`adelicL2FiniteVectorRealization`, `subset_closure_canonicalL2FiniteVectors`,
`adelicL2CuspidalAlgebraicIrreducibility`, `adelicL2CuspidalAlgebraicRealization` and
`adelicL2CuspidalEquivalenceReflection`.

## Boundedness and square integrability

The private theorem `canonicalClassicalCuspidalBoundedMemLp` proves the first clause. Let
`f` be a continuous function on the canonical quotient in
`quotientCuspidalFormSubrepresentation`. The canonical subgroup equals the image of the
canonical central torus (`canonicalSubgroup_eq_imageSubgroup`), so
`continuousQuotientEquiv` gives a continuous function `g` on the positive rational
quotient with `continuousQuotientEquiv g = f`.
`quotientContinuousPullback_continuousQuotientEquiv` shows that `f` and `g` have the
same pullback to \(G(\mathbb A_F)\). Hence `g` lies in
`positiveCuspidalFormSubrepresentation`, by its membership criterion. The canonical
torus is a split component (`isSplitComponent_canonicalComponent`), its character
restriction is injective with finite-index range
(`canonical_characterRestrict_injective`, `canonical_finiteIndex`), and so
`groupSchemePositiveCuspidalFormMemLp` gives a bound `B ≥ 0` for `g` and square
integrability of `g`. The quotient homeomorphism `quotientHomeomorph` transfers the
bound to `f`, and the measure comparison `memLp_continuousQuotientEquiv_iff` transfers
square integrability.

## The classical image

Since `S` is closed and `C` is dense in `S`, `C ≤ S`.

**Single occurrences.** For a Hilbert occurrence `V`, applying
`groupSchemeCanonicalCuspidalFiniteVectorComparison` to the one-member family `{V}`
shows that a vector of `V` lies in `C` exactly when it lies in `Fn`
(`mem_canonicalL2FiniteSubmodule` identifies `Fn` with the finite-vector predicate).
In particular `V ⊓ Fn ≤ C`. By `adelicL2FiniteVectorSmoothness`, `V ⊓ Fn ≤ SM`. The
compact and finite-adelic clauses of `adelicL2FiniteVectorRealization` make `V ⊓ Fn`
stable under `R(k)`, `k ∈ K_∞`, and `R(l)`, `l ∈ G(𝔸_f)`. Its enveloping-algebra clause,
applied to the image of `1 ⊗ X` in the universal enveloping algebra and combined with
`SmoothVectorEnveloping.envelopingAction_ι_tmul`, makes `V ⊓ Fn` stable under the real
Lie derivative `lieDerivative I π X`.

**Finite expansion.** `canonicalFullAEL2CuspidalDiscreteDecomposition` gives a set `A`
of pairwise orthogonal Hilbert occurrences whose sum is dense in `S`. Their
intersections `P a` with `S`, viewed as closed subspaces of the Hilbert space `S`, form
an internal Hilbert sum of `S` (`IsHilbertSum.mkInternal`), and each is invariant under
the cuspidal subrepresentation. `groupSchemeCanonicalCuspidalAlgebraicDecomposition`
then shows that the orthogonal projection of a vector of `C` to each `P a` lies in `C`
and that every vector of `C` is the sum of finitely many of these projections. The
projection to `P a` lies in the Hilbert occurrence `a`, so by the single-occurrence
comparison it lies in `a ⊓ Fn`. So every `x ∈ C` is a finite sum of vectors
`v a ∈ a ⊓ Fn`.

**Consequences.** Each summand `v a` lies in `S ⊓ Fn ⊓ SM`, so `C ≤ S ⊓ Fn ⊓ SM`. A
linear map that maps every `a ⊓ Fn` into itself maps `C` into `C`, since it maps each
summand into `a ⊓ Fn ≤ C`. Applied to `R(k)` and `R(l)`, this gives stability of `C`
under \(K_\infty\) and \(G(\mathbb A_F^\infty)\). The Lie derivative is linear on
smooth vectors (`smoothLieDerivative`), so the derivative of `x` is the sum of the
derivatives of the smooth summands, each in `a ⊓ Fn ≤ C`. Hence `C` is stable.

## Finite vectors and closure are inverse

**From Hilbert to algebraic occurrences.** Let `V` be a Hilbert occurrence. The closure
of `V ⊓ Fn` is contained in `V`, because `V` is closed. Conversely,
`subset_closure_canonicalL2FiniteVectors`, applied to the compact group `K` and the
closed invariant subspace `V`, shows that every vector of `V` is a limit of finite
vectors of `V`. So the closure of `V ⊓ Fn` is `V`. In particular `V ⊓ Fn ≠ 0`, since
otherwise `V` would be the closure of `0`, which is `0`. With the stability and the
inclusion `V ⊓ Fn ≤ C` proved above, `adelicL2CuspidalAlgebraicIrreducibility` (every
stable subspace of `V ⊓ Fn` is `0` or `V ⊓ Fn`) makes `V ⊓ Fn` an algebraic occurrence.

**From algebraic to Hilbert occurrences.** Let `M` be an algebraic occurrence. Then
`M ≤ C ≤ S ⊓ Fn ⊓ SM`, so `adelicL2CuspidalAlgebraicRealization` shows that the closure
of `M` is an irreducible closed invariant subspace with `closure M ⊓ Fn = M`. The
closure is contained in `S`, because `M ≤ C ≤ S` and `S` is closed.

## Equivalence of occurrences

Let `V`, `W` be Hilbert occurrences.

**Unitary equivalence gives an algebraic isomorphism.** Let `U : V → W` be a unitary
isomorphism intertwining the right translations. For a closed invariant subspace `Y`
and an intertwining linear isometric equivalence `J : Y → Z`, the operator
`B = ι_Z ∘ J ∘ p_Y`, where `p_Y` is the orthogonal projection onto `Y` and `ι_Z` the
inclusion of `Z`, is a bounded operator on `E` that agrees with `J` on `Y`. It commutes
with every `R(a)`: `R(a)` preserves inner products (`inner_canonicalL2RightAction`) and
`Y` is invariant under `R(a)` and `R(a⁻¹)`, so `p_Y` commutes with `R(a)`
(`IsotypicTrace.starProjection_commute`). Let `B` and `B'` be these extensions of `U`
and of `U⁻¹`, which also intertwines.

A bounded operator commuting with all `R(a)` preserves `Fn`: it intertwines the
restriction of the action to `K_∞`, so it maps \(K_\infty\)-finite vectors to
\(K_\infty\)-finite vectors (`IsFiniteVector.map`), and it maps a vector fixed by an
open subgroup `L` of `G(𝔸_f)` to a vector fixed by `L`. So `B` maps `V ⊓ Fn` into
`W ⊓ Fn`, `B'` maps `W ⊓ Fn` into `V ⊓ Fn`, and the two restrictions are inverse because
`U⁻¹ ∘ U` and `U ∘ U⁻¹` are identities. The resulting linear isomorphism
`V ⊓ Fn → W ⊓ Fn` commutes with `R(k)` and `R(l)` because `B` does. It commutes with the
real Lie derivatives on these smooth vectors by the chain rule for the orbit maps
(`SmoothIntertwiner.lieDerivative_map`, applied to `B` and the archimedean action).

**An algebraic isomorphism gives unitary equivalence.** This is
`adelicL2CuspidalEquivalenceReflection`, applied to `V`, `W` and the given isomorphism
of finite vectors. Its unitary isomorphism `U` satisfies `U(R(a) x) = R(a) (U x)` for all
`a ∈ G(𝔸_F)` and `x ∈ V`.

## Correspondence with the source

Getz–Hahn, *An Introduction to Automorphic Representations*, Theorem 9.7.3, printed
p. 265 (PDF p. 277), restates Theorem 6.5.3. Its proof is on printed pp. 265–267 (PDF
pp. 277–279).

- The first paragraph of the proof bounds classical cusp forms by Theorem 9.7.1
  (printed p. 264, PDF p. 276) and uses the finite volume of \([G]\) to obtain
  \(\mathcal A^{A_G}_{\mathrm{cusp}}\le L^2_{\mathrm{cusp}}([G])\). The first section
  above is this step; `groupSchemePositiveCuspidalFormMemLp` supplies the bound and the
  square integrability.
- The second paragraph uses Theorem 6.6.4 (printed p. 172, PDF p. 186): the
  \(K\)-finite vectors of a discrete cuspidal automorphic representation form an
  automorphic representation, and equivalence classes on the two sides determine each
  other. Its irreducibility and equivalence parts correspond to
  `adelicL2CuspidalAlgebraicIrreducibility`, the restriction argument above and
  `adelicL2CuspidalEquivalenceReflection`.
- The argument for (9.42) projects an algebraic occurrence to a summand of the discrete
  decomposition (Corollary 9.1.3) with nonzero projection. This module obtains the
  corresponding conclusion, that the closure of an algebraic occurrence is a Hilbert
  occurrence with the original space as its finite vectors, from
  `adelicL2CuspidalAlgebraicRealization`.
- The finite expansion of a classical vector into finite vectors of irreducible
  summands plays the role of (9.40) and (9.41), which express the classical cusp forms
  through the \(K\)-finite vectors of the isotypic parts of
  \(L^2_{\mathrm{cusp}}([G])\).
- The density of finite vectors used to recover a Hilbert occurrence as the closure of
  its finite vectors is the first assertion of Lemma 9.7.2 (printed p. 264, PDF p. 276).
  `subset_closure_canonicalL2FiniteVectors` proves it for every closed invariant
  subspace of \(L^2([G])\).
- The final sentence of the proof derives the class bijection from these facts. In the
  Library the bijection is expressed by the two inverse associations and the
  equivalence of the two notions of isomorphism.

The statement and this proof concern the number-field case of Theorem 9.7.3. The October
2026 errata (`getz-hahn-2024-errata-2026-10`) list no correction to Theorems 6.6.4,
9.7.1, 9.7.3 or Lemma 9.7.2.

Registered source: `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
