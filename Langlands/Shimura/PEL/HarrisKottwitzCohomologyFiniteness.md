# Finiteness of the Harris relative cohomology

`finiteDimensional_relativeCohomology` proves
`HarrisKottwitzCohomologyFinitenessStatement`. For every real representation
and finite-dimensional algebraic coefficient in the Harris real test
function statement, its relative cohomology is finite-dimensional in every
degree. The assertion uses the actual \(K_\infty\)-finite vectors and the
coefficient actions in that statement.

Each \(K_\infty\)-intertwiner into the finite vectors injects into the
intertwiner space with the same source and the original Hilbert-space
target. The finite multiplicity hypothesis of `RealRepresentation` gives
admissibility of the finite vectors.

The adjoint action on the real algebra is
\(X\mapsto kXk^{-1}\), which is continuous in the module topology. A scalar
coefficient of the complexified adjoint action on a pure tensor is the
restriction of a real-linear functional on the real algebra with values
in \(\mathbb C\). Extending that functional and passing to sums proves
scalar continuity. For the algebraic coefficient the orbit maps are
continuous by evaluation at the universal similitude, followed by the
continuous real-to-complex point map and the scalar-tower comparison.

Applying `HarishChandraPair.finiteDimensional_equivariantTensorCochains`
to these two finite-dimensional source actions and the admissible finite
vectors gives `finiteDimensional_equivariantCochains`. The relative
cochains are a subspace of these equivariant cochains. The same hypotheses
give the finite-dimensional cohomology by
`HarishChandraPair.finiteDimensional_tensorCohomology`. This supplies the
finiteness of the dimensions in Lemma 3.2 of
R. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), printed p. 659 (PDF p. 7).
[Original article](https://doi.org/10.1007/BF02100620)

The argument behind `finiteDimensional_tensorCohomology` follows the
exterior-power model of relative cochains in A. W. Knapp and D. A. Vogan,
*Cohomological Induction and Unitary Representations* (1995), equation
(2.127a), printed pp. 164–165 (PDF pp. 186–187). There a relative cochain
is a \(K\)-homomorphism \(\Lambda^q\mathfrak p\to V\) on an
\(\operatorname{Ad}(K)\)-invariant complement \(\mathfrak p\). The Lean
proof needs no choice of complement. It includes the relative cochains
in all \(K\)-equivariant alternating forms on the whole Lie algebra.
Through the universal property of the exterior power and the dual
coefficient, such a form becomes a \(K\)-intertwiner from the
finite-dimensional source \(\Lambda^q\mathfrak g\otimes\xi^*\) into the
finite vectors. The details are in
[RelativeCohomologyFiniteness](../../Representation/Archimedean/RelativeCohomologyFiniteness.md).
