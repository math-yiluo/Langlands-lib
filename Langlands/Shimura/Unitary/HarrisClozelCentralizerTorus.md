# The unitary torus of a rational centralizer

Fix a rational similitude in a unitary division datum and assume that its
centralizer algebra $B$ is commutative. Let $τ$ be the restriction of the
involution to $B$. For a chosen rational basis, `unitaryCentralizer_isTorus`
proves that the unitary group scheme of $(B,τ)$ is a torus.

The argument adapts `HarrisKottwitzRegularCentralizerTorus` to the
multiplier-one subgroup. The algebra $B$ is a division algebra and hence,
by commutativity, a field. It is finite étale over the rationals. A central
scalar $z-\bar z$ with $z\ne\bar z$ gives an anti-invariant unit in $B$.
Apply `etaleUnitarySplitTorusIso` to get the splitting over the algebraic
closure. `chartCentralizerGroup` is its scalar extension to the local
field, which remains a torus by `IsTorus.baseChange`.

If a local unitary point has underlying unit the scalar extension of the
rational unit, `unitaryCentralizerOn_eq_diagonal` identifies its affine
test centralizer with `diagonalUnitaryCentralizer`. This follows by
computing the coefficient map on a pure tensor. Under the same
commutativity assumption, `commute_of_testUnit_diagonal` applies the flat
base change of centralizer algebras to show that the full algebra
commutant stays commutative on each test.
