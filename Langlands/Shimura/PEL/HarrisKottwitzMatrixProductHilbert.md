# The product Hilbert realization of the signature unitary group

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §1, p. 655, identifies the real points of the multiplier-one
group with a product of unitary groups. With the signatures of Harris and
Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, §I.7,
Lemma I.7.1(2), pp. 52–53 (with the sign of the Hermitian form reversed), the
distinguished factor has signature \((n-1,1)\) for \(n>0\) and the other
factors are positive definite. This module constructs, on the matrix model,
the tensor product of a supplied realization of the distinguished factor with
a supplied matrix representation of the compact factors: the coordinate tensor
representation of the product group, transported along the group product
isomorphism. Write \(U\) for `HarrisUnitaryGroup n I d`,
\(U_1\) for the distinguished factor `HarrisUnitaryGroup n Unit ()`, \(J\) for
the compact complement `harrisMatrixCompactComplement n d`, and
\(e\colon U_1\times J\to U\), \((a,c)\mapsto \iota(a)c\), for the continuous
group isomorphism `harrisMatrixUnitaryProductEquiv` (with \(\iota\) the factor
inclusion `harrisFactorInclusion`).

## Inverse of the product isomorphism

`harrisMatrixUnitaryProductEquiv_symm_inclusion` and
`harrisMatrixUnitaryProductEquiv_symm_complement` give
\(e^{-1}(\iota(a))=(a,1)\) and \(e^{-1}(c)=(1,c)\).
`harrisMatrixUnitaryProductEquiv_symm_fst_mem` says that for \(k\) in the compact
testing subgroup \(K\) = `harrisUnitaryCompact n I d`, the first component of
\(e^{-1}(k)\) lies in the distinguished compact testing subgroup
\(K_1\) = `harrisUnitaryCompact n Unit ()`.

## The product action

Let \(R\) be a realization of the distinguished factor
(`HarrisMatrixRealRepresentation.{0,h} n Unit ()`, acting on the Hilbert space
\(V\)) and \(\tau\colon J\to M_m(\mathbb C)\) a monoid homomorphism. Let \(H\)
be the \(L^2\) direct sum of \(m\) copies of \(V\) (`PiLp 2`).
`harrisMatrixProductAction n d R τ` is the homomorphism \(U\to\) (continuous
linear operators on \(H\)) obtained by composing \(e^{-1}\) with the tensor
representation `matrixTensorRepresentation R.action τ` of \(U_1\times J\). By
`harrisMatrixProductAction_apply`, if \(e^{-1}(g)=(a,c)\) then
\[
  (g\cdot x)_i=\sum_{l}\tau(c)_{il}\,R(a)\,x_l .
\]
`harrisMatrixProductAction_inclusion` says that \(\iota(a)\) acts on each
coordinate by \(R(a)\), and `harrisMatrixProductAction_complement` says that
\(c\in J\) acts by the matrix \(\tau(c)\) on the coordinates.

## Statement

`HarrisMatrixProductHilbertStatement n d R τ` is the conjunction of:

1. if \(\tau\) is continuous, the action is jointly continuous
   (`IsContinuousRepresentation`);
2. if every \(R(a)\) preserves the inner product of \(V\) and every \(\tau(c)\)
   is a unitary matrix, then every \(g\in U\) preserves the inner product of
   \(H\);
3. if \(m>0\) and the only subspaces of \(\mathbb C^m\) stable under all
   \(\tau(c)\) are \(0\) and \(\mathbb C^m\), the action is topologically
   irreducible (`IsTopologicallyIrreducible`);
4. a vector \(x\in H\) is \(K\)-finite for the restriction
   `harrisMatrixCompactAction n I d` of the action to \(K\) if and only if
   every coordinate \(x_i\) is \(K_1\)-finite for the restriction of \(R\) to
   \(K_1\);
5. the restriction to \(K\) is admissible (`IsAdmissibleGKModule`).

No hypothesis on \(\tau\) is needed for items 4 and 5: they use only the
admissibility and the compact-finite vectors of \(R\).

## Proofs

Each item is transported through \(e\) from the general results of
`Langlands.Representation.Archimedean.MatrixTensorHilbert`.
`isContinuousRepresentation_harrisMatrixProduct` composes the joint continuity
of the tensor representation (`isContinuousRepresentation_matrixTensor`, using
`R.continuous_action`) with the continuous map \((g,x)\mapsto(e^{-1}(g),x)\).
`inner_harrisMatrixProductAction` is `inner_matrixTensorRepresentation`.
`isTopologicallyIrreducible_harrisMatrixProduct` applies
`isTopologicallyIrreducible_matrixTensor` (with the irreducibility of \(R\)): a
closed \(U\)-invariant subspace is invariant under \(U_1\times J\), because the
element \(p\) acts as \(e(p)\).

`isFiniteVector_harrisMatrixProduct_iff` applies
`isFiniteVector_matrixTensor_iff` with \(K\) acting through the restriction of
\(e^{-1}\) to \(K\), with \(\iota\) the inclusion of \(K_1\) in \(U_1\), and with the
group homomorphism `harrisMatrixCompactFactorInclusion n d` from \(K_1\) to \(K\).
The hypotheses of that lemma are `harrisMatrixUnitaryProductEquiv_symm_fst_mem`
and `harrisMatrixUnitaryProductEquiv_symm_inclusion`.
`isAdmissible_harrisMatrixProduct` applies `isAdmissibleGKModule_of_coordinates`
to the continuous inclusion `harrisMatrixCompactFactorInclusion n d`, the
coordinate projections \(H\to V\), and `R.admissible`. The projections
intertwine the included \(K_1\)-action with \(R\) by
`harrisMatrixProductAction_inclusion`, and a vector whose coordinates all vanish
is zero. `harrisMatrixProductHilbert_statement` collects the five results.
