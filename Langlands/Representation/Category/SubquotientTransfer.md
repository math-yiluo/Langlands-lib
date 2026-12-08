# Moving irreducible subquotients along semisimple targets, finite powers and exact functors

This module collects general facts about actual subquotients of complex representations that
are used to locate irreducible constituents of products of genuine representations of
Kazhdan–Patterson covers. They are standard; the formulations here are internal to the Library.

Throughout, `WeylBranchPieces.IsSubquotient A X` means that some subrepresentation of \(A\)
maps onto \(X\) by an intertwiner (an *actual* subquotient). For smooth representations,
`SmoothRep.IsSubquotient` is the same notion (`SmoothRep.isSubquotient_iff_representation`).

## Subquotients of representations

Let \(G\) be a group and \(A\), \(X\), \(Y\) complex representations of \(G\).

- `WeylBranchPieces.exists_surjective_of_isSemisimple`. If \(A\) is semisimple and \(X\) is an
  actual subquotient of \(A\), then some intertwiner \(A\to X\) is surjective.
  *Proof.* Write \(X\) as a quotient of a subrepresentation \(U\) of \(A\). Choose a complement
  \(U'\) of \(U\) in the lattice of subrepresentations; the linear projection onto \(U\) along
  \(U'\) (`Submodule.projectionOnto`) commutes with \(G\), so it is an intertwiner
  \(A\to U\), and composing with \(U\to X\) gives a surjection.
- `Langlands.Classification.A6ii.isSubquotient_of_injective`. The source \(Y\) of an injective intertwiner
  \(j:Y\to A\) is an actual subquotient of \(A\). *Proof.* The image of \(j\) is a
  subrepresentation of \(A\), and the inverse of \(j\) onto its image
  (`LinearEquiv.ofInjective`) is an intertwiner.
- `WeylBranchPieces.IsSubquotient.apply_eq_smul`. If \(g\in G\) acts on \(A\) as the scalar
  \(t\), then \(g\) acts as \(t\) on every actual subquotient of \(A\). *Proof.* It acts as
  \(t\) on the subrepresentation, and the quotient map commutes with \(g\) and is linear.
- `WeylBranchPieces.IsSubquotient.of_piRepresentation`. If \(X\) is irreducible and an actual
  subquotient of the product \(E^c\) of \(c\) copies of a representation \(E\)
  (`Clifford.piRepresentation`), then \(X\) is an actual subquotient of \(E\).
  *Proof.* Let \(q:U\to X\) be the surjection from a subrepresentation \(U\) of \(E^c\). For
  \(j\le c\) let \(P(j)\) say that \(q\) vanishes on the elements of \(U\) whose coordinates
  below \(j\) vanish. \(P(c)\) holds trivially, and \(P(0)\) fails because \(q\) is onto the
  nonzero \(X\). So there is \(j<c\) with \(P(j)\) false and \(P(j+1)\) true. On the
  subrepresentation \(U_1\) of elements of \(U\) whose coordinates below \(j\) vanish, the
  kernel of the \(j\)-th coordinate map \(U_1\to E\) lies in the kernel of \(q\) (this is
  \(P(j+1)\)), so \(q\) descends (`WeylBranchPieces.exists_descend`) to a map from the image
  \(E'\subseteq E\) of that coordinate to \(X\). It is nonzero because \(P(j)\) fails, hence
  onto the irreducible \(X\). So \(X\) is a quotient of the subrepresentation \(E'\) of \(E\).

## Exact functors and restriction

- `ObjectRepFiltration.exists_irreducible_subquotient_of_map_ne_zero`. Let \(A\) be a smooth
  representation of finite length, \(J\) a functor of smooth representations that preserves
  zero morphisms and short exact sequences of intertwiners, and
  \(f:J(A)\to\tau\) a nonzero intertwiner into a representation \(\tau\). Then some
  irreducible actual subquotient \(E\) of \(A\) has a nonzero intertwiner \(J(E)\to\tau\).
  *Proof.* Take a composition series of \(A\)
  (`isFiniteLength_iff_exists_compositionSeries`,
  `LengthCriterionProof.hasCompositionSeriesLength_of_compositionSeries`). Its image under
  \(J\) is a filtration of \(J(A)\) whose grades are \(J\) of the grades of the series
  (`ObjectRepFiltration.exactSmoothImageGradedIso`). Some grade carries a nonzero map induced
  by \(f\) (`exists_mapFromGraded_ne_zero`); the corresponding grade of the series is the
  required \(E\) (`smoothGradedObject_isSubquotient`).
- `SmoothRep.restrictSubgroupFunctor_mapsShortExactIntertwiners`. Restriction to a subgroup
  (`SmoothRep.restrictSubgroupFunctor`) keeps the underlying linear maps, so it preserves short
  exact sequences of intertwiners.

## External tensor products

- `FiniteTensor.exists_comp_externalMap_ne_zero`. Let \(\rho_i\) (\(i\) in a finite index set)
  be representations of groups \(H_i\), and in every factor let finitely many
  subrepresentations \(U_{i,1},\dots,U_{i,m_i}\) span \(\rho_i\). If an intertwiner \(w\) out
  of the external tensor product \(\boxtimes_i\rho_i\) (`FiniteTensor.external`) is nonzero,
  then for some choice \(j\) of one index in every factor the restriction of \(w\) to
  \(\boxtimes_i U_{i,j_i}\) (along `FiniteTensor.externalMap` of the inclusions
  `WeylBranchPieces.subtypeMap`) is nonzero. *Proof.* Otherwise write every coordinate of a
  pure tensor as a sum of elements of the \(U_{i,j}\)
  (`Submodule.mem_iSup_finset_iff_exists_sum`) and expand multilinearly; every term vanishes,
  so \(w\) vanishes on pure tensors and hence is zero.
