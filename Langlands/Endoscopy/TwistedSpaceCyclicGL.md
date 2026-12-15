# The cyclic orbital integral in the chart at one

`Langlands.Endoscopy.TwistedSpace.cyclicGL` proves `CyclicGLStatement`
from `Langlands.Endoscopy.TwistedSpaceExamples` by comparing the defining
actions. Write $G=\mathrm{GL}_n(E)$ and $\theta=\mathrm{entrywiseAut}(\sigma,n)$.
In `sigmaSpace σ n` the left action is multiplication and the right action
sends $(a,x)$ to $a\theta(x)$.

The chart $c$ at one sends $x$ to $x\cdot 1=x$. The underlying automorphism
of `continuousAd` sends $x$ to $c^{-1}(1\cdot\theta(x))$. By extensionality
and the inverse equivalence law, identifying this automorphism with $\theta$
reduces to $1\cdot\theta(x)=\theta(x)\cdot 1$, which follows from the two
unit laws.

For arbitrary $a\in G$, conjugation by $x$ in this model reduces to
$x^{-1}a\theta(x)$. The stabilizer therefore has exactly the membership
predicate of `BaseChange.sigmaCentralizer σ n a`. The subgroups are
definitionally equal in Lean, since the subgroup laws are proofs. Both
`orbitFunction` and `TraceFormula.twistedOrbitFunction` use
`QuotientIntegration.descend` on the same function
$x\mapsto f(x^{-1}a\theta(x))$ on $G$. Proof irrelevance again makes the
two descended functions definitionally equal.

Thus the integrability propositions coincide for the supplied measure $\nu$
on the same left quotient. The two total Bochner integrals also coincide by
reflexivity, since `BaseChange.sigmaOrbitalIntegral` abbreviates the twisted
orbital integral for $\theta$. This comparison requires no convergence claim.
Cyclicity and compatibility of the measures specify the base change setting
of the statement. The identities themselves use only the actions and the
common quotient measure.
