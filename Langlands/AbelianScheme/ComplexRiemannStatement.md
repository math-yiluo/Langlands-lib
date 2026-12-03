# Riemann's theorem on algebraization and full faithfulness

`ComplexRiemannForm` consists of an integral form on the period lattice and
its real extension. The real form is alternating, invariant under the
complex structure, and positive in the convention `B(x, i x) > 0` for
nonzero `x`. The agreement condition identifies the restriction to the
lattice with the integral form.

`ComplexTorusAlgebraizationStatement` starts with a discrete lattice
spanning the underlying real space of a finite dimensional complex space
and a Riemann form on it. It asks for an actual abelian scheme over
`Spec ℂ` and a complex linear isomorphism carrying the given lattice onto
the kernel of its complex exponential. In the quotient presentation the
same linear isomorphism identifies the given torus with the complex points
of the abelian scheme.

`ComplexTorusFullFaithfulnessStatement` asks for the unique algebraic
group homomorphism inducing the given complex linear map on the covering
spaces when it carries periods to periods. Its map on the covering spaces
is the relative algebraic Lie differential in the chosen coordinates.
These two assertions give `ComplexRiemannStatement`.

The algebraization is the projectivity criterion and algebraic realization
in J. S. Milne, *Introduction to Shimura Varieties*, §6, Theorems 6.7 and 6.8,
printed p. 319 (PDF p. 331). Proposition 6.5, printed p. 318 (PDF p. 330),
gives the complex linear lifts. Theorem 6.8 uses Chow's theorem to make
the induced holomorphic maps between the algebraic tori algebraic.
Literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
