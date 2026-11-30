# Renard VI.7.2: the finite induced-cuspidal embedding, proof

`Langlands.Aubert.General.RationalPointFamily.rationalCuspidalInducedEmbedding`
proves exactly
`Langlands.Aubert.General.RationalPointFamily.RationalCuspidalInducedEmbeddingStatement.{u, v}`
(module `Langlands.Representation.CuspidalSupport.RationalCuspidalInducedEmbeddingStatement`).
[Statement](RationalCuspidalInducedEmbeddingStatement.md)

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French version
dated 9 July 2026, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`, VI.7.2,
printed pp.182–183 / PDF pp.188–189. There `Cusp(G)` is the product, over the
standard parabolic subgroups `P = MN`, of the cuspidal factors `M(M)_sc`. The
functor `I` sends a family `(ρ_M)_P` to the sum of the normalized inductions
`i_P^G(ρ_M)`. The functor `R` sends `V` to the family of cuspidal parts of its
Jacquet modules `r_P^G(V)`. The Lemma shows (i) that `R` is left adjoint to `I`,
(ii) that `R` and `I` are exact and faithful and (iii) that the adjunction unit
`V → IR(V)` is injective. The paragraph after the Lemma concludes that every
smooth representation embeds into a sum over the standard parabolics of
representations induced from cuspidal representations of their Levis. The
theorem here is this conclusion. The sum is finite because there are finitely
many standard parabolics.

## What is proved

The theorem has no hypotheses beyond the binders of the statement. Take a
nonarchimedean local field `k` in universe `u` and a connected reductive group
scheme `G` over `k`. Take a maximal split torus `i : T.toGrp ⟶ G` and a generic
cocharacter `ν`. Give `RationalPoint k G.X` the point topology, which must be
locally compact, a nonarchimedean group and Hausdorff. The statement also keeps
the structural premises `hStandard : StandardCocharacterStatement`,
`hInter : StandardLeviIntersectionStatement`, `hRoots : HasRelativeRootSystem i`
and the closedness `hU`, `hM` of the actual standard unipotent radicals and Levis.
Under these premises, every smooth complex representation `E` with carrier in
`Type v` has the following. For each standard index `I` there is a smooth complex
representation `τ I` of the standard Levi `levi i ν I`, with carrier in
`Type (max u v)`, which satisfies `IsLeviCuspidal`. And there is an injective
intertwining map from `E` into
`SmoothRep.directSum (fun I => (normalizedInductionFunctor h_I (hU I)).obj (τ I))`.
Here `h_I` is the semidirect decomposition
`isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν I`.
The index `I` ranges over the finite type `Finset (SimpleRoot i ν)`. No
admissibility, finite length, finite generation, cuspidal decomposition or
faithfulness of an adjunction unit is assumed. The theorem uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## The proof

The proof is one application:

```
rationalCuspidalInducedEmbedding_of_wholeStatement
  CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, v}
```

- `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
  (module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`)
  proves `RationalWholeCuspidalCategoryDecompositionStatement.{u, v}`. This is the
  first decomposition of Renard VI.3.5: the category of smooth complex
  representations splits into the factor whose actual subquotients are all
  cuspidal and the factor with no nonzero cuspidal actual subquotient.
  [Proof of VI.3.5](RationalWholeCuspidalDecompositionProof.md)
- `rationalCuspidalInducedEmbedding_of_wholeStatement` (module
  `Langlands.Representation.CuspidalSupport.RationalCuspidalInducedEmbeddingFromWhole`)
  derives `RationalCuspidalInducedEmbeddingStatement.{u, v}` from that statement
  at the same universes.
  [Reduction](RationalCuspidalInducedEmbeddingFromWhole.md)

## How the embedding is built

The reduction builds the embedding as follows.

1. The standard Levi scheme `Standard.leviScheme i ν (rootSet i ν I)` is
   connected reductive, by `standardLeviScheme_isConnectedReductive` together
   with `dynamicCentralizerReductive`. Its maximal split torus has a relative
   root system, by `HasRelativeRootSystem.of_standardLeviTorusFactor`. Then
   `hasLeviCuspidalRemainderSplitting_of_wholeStatement` applies VI.3.5 to the
   literal Levi `levi i ν I`. It splits every Jacquet module
   `(jacquetFunctor h_I (hU I)).obj E` into a cuspidal part and a remainder.
   This is `rationalLeviJacquetCuspidalRemainderSplitting_of_wholeStatement`.
2. `cuspidalJacquetProjectionTarget_of_splittings` turns each splitting into a
   cuspidal representation `τ I` of `levi i ν I`, with carrier in
   `Type (max u v)`. It also gives an intertwining map `p I` from the Jacquet
   module of `E` to `τ I`. Composing with `p I` sends no nonzero map from a
   cuspidal representation to zero. In the source, `τ I` plays the role of
   the cuspidal part `r_P^G(V)_sc`.
3. `finiteCuspidalInducedEmbedding_of_projections` applies Frobenius
   reciprocity, `FirstAdjointness.backward`, to each `p I`. This gives a map from
   `E` to the normalized induction of `τ I`. Their sum over the finite index is
   the map `f` into the actual direct sum. The standard unipotent radicals
   are unimodular and are limits of compact subgroups, by
   `standardUnipotent_isUnimodular_of_standardCocharacterStatement` and
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`.
4. Suppose the kernel `B` of `f` is nonzero.
   `exists_nontrivial_isLeviCuspidal_jacquet_arbitraryCarrier` then gives an
   index `I` at which the Jacquet module of `B` is nonzero and cuspidal. This is
   the minimal-parabolic argument of the source. The inclusion `B → E` induces an
   injective map of Jacquet modules, and its composition with `p I` is zero.
   By step 2 the map is then zero, which is impossible for an injective map
   out of a nonzero module. So `B = 0` and `f` is injective.

The source proves the stronger fact that the specific unit `V → IR(V)` of
the adjunction (i) is injective, using the exactness and faithfulness of (ii).
The Lean proof uses the same components, the cuspidal parts of the Jacquet
modules and Frobenius reciprocity. It argues directly on the kernel of their
sum. It does not construct the functors `I`, `R` or their adjunction, and it
uses neither exactness of induction nor faithfulness of `I` or `R`. Because the
statement only asserts that an embedding exists, it is not bound to the unit
of the source.
