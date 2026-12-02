# The exponential of a complex abelian scheme

For an abelian scheme over the actual `Spec ℂ`, `ComplexLie` is obtained by
taking global sections of the relative Lie module. `ComplexPoints` is the
abelian group of actual scheme sections, with its additive notation.
`complexPointTopology` is the point topology from the affine charts of the
scheme, transported to the identity test by `rationalSchemeTopology`.

`ComplexExponential` uses a finite complex linear coordinate system for the
algebraic Lie space. Its exponential is a quotient homomorphism onto the
complex points. The actual kernel is discrete and spans the underlying real
vector space, expressed by `DiscreteTopology` and `IsZLattice ℝ`. These are
the period-lattice conditions for the complex torus description. The
holomorphy condition tests after evaluating regular functions on opens of the
scheme. The derivative condition tests each complex line at zero. It
identifies the derivative of each evaluation with the corresponding
algebraic tangent derivation of the germ at the identity. The zero extension
of a local function is used only at points whose image lies in its domain.

`ComplexExponentialStatement` asserts a choice of these charts whose
exponentials commute with the actual maps of abelian schemes. Naturality
compares the algebraic differential on the Lie spaces with the map on
complex points. The formulation describes the forward construction of a
complex torus from an abelian variety.

J. S. Milne, *Introduction to Shimura Varieties*, §6, printed pp. 317–319
(PDF pp. 329–331), identifies the exponential of a complex abelian variety as
its quotient by the period lattice and describes the complex linear lifts of
maps in Proposition 6.5. The proof of Theorem 6.8 uses the analytic functor on
abelian varieties. Milne cites Mumford, *Abelian Varieties* (1970), p. 2, for
the exponential construction. Literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
