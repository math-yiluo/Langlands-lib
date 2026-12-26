# Finite Galois levels of everywhere locally trivial torsor classes

The module `Langlands.GroupScheme.NumberFieldHasseKernelGaloisLevel` proves two of the three
parts of `NumberFieldHasseKernelGaloisStatement` (see
[NumberFieldHasseKernelGalois](NumberFieldHasseKernelGalois.md)) for a smooth affine group $G$
over a number field $F$: the Galois class of an everywhere locally trivial torsor class lies in
`GaloisKernel` (`galoisClass_mem_galoisKernel`), and `galoisClass` is injective
(`galoisClass_injective`). Both arguments pass to a finite Galois level.

## Covers and embeddings

`coverEmbedding r` is the algebra embedding $L \to M$ underlying a morphism
$r : \operatorname{Spec} M \to \operatorname{Spec} L$ of field covers over $F$, obtained from the
full faithfulness of Mathlib's `algSpec` (`map_coverEmbedding`, `coverMap_eq`).
`isLocallyConstant_restrictNormal` shows that restriction of automorphisms to a finite normal
subextension is locally constant for the Krull topology: its kernel contains the fixing subgroup of
the image field, which is open (`IntermediateField.fixingSubgroup_isOpen` through
`krullTopology_mem_nhds_one_iff`).

## Finite levels

`galoisClass_mk_of_cohomologous` computes the Galois class of a torsor class from any cohomologous
cocycle on the algebraic-closure cover. `exists_level` turns the published
`Cocycle.exists_finiteGaloisRepresentative` (a smooth affine torsor has a point over a finite
Galois extension) into an intermediate field $E \subseteq \bar F$, finite and Galois over $F$, and
an everywhere locally trivial cocycle $\nu$ on $\operatorname{Spec} E$ whose refinement
`ν.refine (coverMap F E (AlgebraicClosure F))` is cohomologous to the given cocycle: the abstract
finite field of the representative is identified with the image of its embedding. By
`value_refine`, the values of the refinement at $\sigma$ are the extensions of the values of
$\nu$ at $\sigma|_E$, so they are locally constant (`isLocallyConstant_value_refine`).

## Local conditions

Let $K$ be a field over $F$ and $j : \bar F \to \bar K$ an $F$-embedding.
`restrictNormal_decompositionMonoidHom` identifies the restriction to $E$ of the decomposition map
of $j$ at $\sigma \in \operatorname{Gal}(\bar K/K)$ with the restriction of $\sigma$ to $E$ (embedded
through $j$), and `affineMap_relativeExtend` composes the extensions of points. With these,
`isLocallyTrivialAt_of_isTrivial` deduces `IsLocallyTrivialAt` from triviality of $\nu$ over $K$,
using the published `exists_galois_coboundary_of_baseChange_isTrivial`.
`galoisClass_mem_galoisKernel` applies it at the finite places and the real places with the
standard embeddings `PlaceEmbeddings.standard F`.

## Injectivity

`coverMap_comp_coverMap` and `refine_refine_toFun` compare refinements through an intermediate
level, and `cohomologous_congr` transports cohomology along cocycles with equal values.
`cohomologous_of_value_eq` is the comparison of two finite levels $E, E'$: suppose the values of
the two refined cocycles differ by a point $d \in G(\bar F)$. The stabilizer of $d$ is open
(`InnerFormGalois.isLocallyConstant_smul`), so it contains the fixing subgroup of a finite normal
$L_0$; on $M = E \sqcup E' \sqcup L_0$ the point $d$ descends to $G(M)$
(`GaloisPoint.relativeAlgebraicDescend`), the values at level $M$ differ by this descended point
(injectivity of `relativeExtend`, surjectivity of restriction), and the published
`toFun_eq_of_value_eq` gives cohomologous cocycles at level $M$, hence after refinement.
`galoisClass_injective` combines this with `exists_level`.
