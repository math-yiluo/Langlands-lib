# Residual blocks in a proper Levi

`ResidualTransportStatement` supplies the arithmetic conditions in
`LowerInducing` for an empty residual part and for a lower comparison
with the same involution on the GL field. This is an internal step
towards the discrete comparisons in Arthur, *The Endoscopic Classification
of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and (1.5.3)–(1.5.5),
and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and (2.5.1)–(2.5.8).

`Target.AgreesBelow` compares the upper and lower determinant conditions
and, for positive lower standard degree, their required parities. The
statement gives this agreement in each of the following situations.

* Both targets are odd special orthogonal.
* Both are symplectic or both are even special orthogonal, with the same
  quadratic character. For even special orthogonal targets each degree
  satisfies its own condition on a plane.
* Both are unitary with the same datum, including $\kappa$ and
  $\chi_\kappa$, and their standard degrees satisfy $N=2a+k$, with $k$
  the lower degree.

The empty residual set passes `Fits` exactly when every prescribed
determinant character is trivial. This includes targets without a
determinant condition.

For a lower datum `L`, assume agreement of the targets, equality of the
cuspidal type functions and equality of the embeddings on every fixed
cuspidal class after applying `L.τ` to the lower one. A `CountedConclusion`
for the lower source then implies `LowerTransport` when the closed
fibres on its display agree with those of `L.G`. The display may be
`L.G.D` itself. This uses only a strictly smaller degree by `L.lt`.
The rule reading the selected inducing parts and the compatibility of
the embeddings for those parts remain separate inputs.
