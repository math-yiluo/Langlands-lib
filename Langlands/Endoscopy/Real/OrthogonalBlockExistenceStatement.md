# Detecting distinct orthogonal blocks by the centralizer

Fix a complex orthogonal representation $\rho$ on the standard space
$V$ of dimension $2(m+1)$. Suppose the associated representation on
columns is completely reducible. `OrthogonalBlockExistenceStatement`
states that the centralizer inside $\mathrm{SO}(V)$ is finite if and
only if $\rho$ is a direct sum of pairwise inequivalent irreducible
representations admitting invariant nondegenerate symmetric forms. The
sum is expressed by `OrthogonalBlocks` with a finite numbering. The
original acting group is arbitrary.

This is a criterion for using the block calculation of Appendix E.1,
pp. 195–197 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), in the
parameter conventions of §1.5. It concerns literal finiteness. For
instance, the connected complex dual of $\mathrm{SO}_2$ is a torus.
A finiteness test modulo a central torus cannot be substituted without a
further argument.

The criterion is stated here. For the forward direction, finiteness of
the special centralizer implies finiteness of the full one, since the
determinant only takes two values. A projection onto a summand along
the others must then be self-adjoint. Consequently distinct summands
are orthogonal and each restriction of the form is nondegenerate.
An isomorphism between different summands, extended by zero, could
never be self-adjoint. Conversely, `OrthogonalBlockCentralizerStatement`
computes a finite group of signs for such a decomposition.

Two reductions are proved in the module.

* `FiniteIsometryCentralizerStatement.selfadjoint` uses the skew-adjoint
  vanishing conclusion of `FiniteIsometryCentralizerStatement` for a
  symmetric nondegenerate bilinear form over a field of characteristic
  zero. The proof constructs the adjoint of a commuting operator. It
  commutes with the same isometries by invariance and nondegeneracy.
  Subtracting the original operator gives a commuting skew-adjoint
  endomorphism, hence zero.
* `OrthogonalBlockExistenceStatement.realWeil` uses the criterion,
  `OrthogonalSectionStatement` and `CommutingSemisimplicityStatement`.
  For a real Weil section whose standard image satisfies `IsL`, the
  pointwise semisimplicity hypothesis on the complex subgroup follows
  from `IsL` itself. The real Weil reduction gives complete reducibility,
  and the section comparison identifies the dual centralizer with the
  special centralizer. Thus the conditional equivalence for real sections
  has no additional block or complete reducibility hypothesis.
