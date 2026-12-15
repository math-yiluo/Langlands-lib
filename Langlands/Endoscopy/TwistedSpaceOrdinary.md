# Ordinary orbital integrals in the chart at one

`Langlands.Endoscopy.TwistedSpace.ordinaryComparison` proves `OrdinaryStatement`
from `Langlands.Endoscopy.TwistedSpaceExamples` by specializing the two actions
of `ofAut` to the identity automorphism of a topological group $G$ with its
Borel measurable structure.

The chart at $1$ sends $x$ to $x\cdot 1=x$. To identify `continuousAd` at $1$,
compare its values with those of `ContinuousMulEquiv.refl G`. The adjoint map
applies the inverse chart to the right orbit point $1\cdot x$. Applying the
chart to both sides therefore reduces the pointwise equality to
$1\cdot x=x\cdot 1$.

For each $a\in G$, the stabilizer condition is $x^{-1}a x=a$. This is the
defining condition of `TraceFormula.twistedCentralizer (MonoidHom.id G) a`,
which `TraceFormula.twistedCentralizer_id` identifies with
`Subgroup.centralizer {a}`.

Keeping the identity-twist presentation of the subgroup lets both orbit
functions use the same quotient $Z_G(a)\backslash G$. Both apply
`QuotientIntegration.descend` to $x\mapsto f(x^{-1}a x)$. The proofs of
invariance are immaterial by proof irrelevance, so the descended functions
are definitionally equal. For the supplied quotient measure $\nu$ the two
integrability predicates thus coincide, as do the two total Bochner integrals.
This uses no change of variables and requires no appeal to measure compatibility.
The equivalence leaves convergence for a particular $f$ open.
