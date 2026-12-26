# When is the reduced affine Springer fibre projective?

`SpringerCompactStatement` gives the case of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 3.4.1, p. 43, in which the
maximal free quotient of the Picard component group is trivial. The
criterion for this case is a consequence of the boundedness and
translation properties of the affine Springer fibre.

Work with a split pinned group in good characteristic over a finite field
and a Springer comparison. Take a generically regular semisimple parameter
on the disc over an algebraic closure $K$. Fix a finite type presentation
of the Picard functor, a projective presentation of the affine Springer
functor and a scheme reduction $R$ of the latter. The following conditions
are equivalent.

* $R$ is quasi-compact over $K$.
* $R$ is projective over $K$.
* One stage contains all $K$-points of the Springer functor.
* Every Picard $K$-point has some positive power in the identity
  component, using the geometric topology of the Picard presentation.

For any lift of the maximal free component quotient as in
`SpringerComparison.IsComponentLift`, these conditions are also equivalent
to triviality of its lattice. In this case the action admits a projective
fppf quotient. The projectivity criterion concerns the fibre itself. When
the lattice is nontrivial, projectivity of the quotient is a separate
assertion.
