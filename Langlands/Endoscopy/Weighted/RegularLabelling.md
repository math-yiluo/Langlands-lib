# Common labels of regular parameters

Let $\pi$ be a finite unramified quotient of the absolute Galois
group with target $\Gamma$. Let $\pi_0$ be a map to $\Gamma$ from the
Galois group of the finite residue field $k$. Fix a lattice action
$\rho$ of $\Gamma$ by root datum automorphisms and a set of Levi roots
$S$. The `StableLabelSpace` consists of admissible label orbits under
the Levi Weyl group that are fixed for the action given by $\rho\pi_0$
and the graded tame action. In particular it is defined over the shared
residue data.

Here the parameters are the regular fixed orbits over the separable
closure in `RegularParameter`. The graph `RegularParameter.HasLabel`
asks for a tame regular fixed orbit with the indicated geometric image
and the indicated graded label. `IsRegularLabelling` requires the graph
of the function to be exactly this relation, surjectivity onto the
common label space, and integrality exactly when every label depth is
nonnegative.

`RegularLabellingStatement` asserts existence and uniqueness of such
a function for a given grading. It assumes matching quotient maps in
the sense of `TameFrame.MatchesQuotient` and a finite group of datum
automorphisms containing both the Weyl group and the image of $\rho$,
with order prime to the residue characteristic. It expresses the
regular parameter version of the surjection of Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §7.1, pp. 1809–1811, used for changing fields in §8.7,
p. 1817. The integral test is the depth-zero specialization of the
filtration comparison.

`regularLabelling_of_lift` proves this assertion **conditional on** the
tame automorphism, descent and section statements, the toral algorithm
and lifting statements, and the comparison `StableParameterStatement`.
Divisibility gives invertibility of the Weyl order over $\bar k$.
`FieldFrame.natCast_isUnit` passes nonvanishing back through the
residue field and the ring of integers and then to the separable
closure. This supplies the two order conditions for the equivalence of
parameter spaces. Its inverse identifies the label graph with the
one on the tame orbit. The forward construction there gives the
function and its depth test. Lifting a stable admissible label and
using the equivalence in the other direction proves surjectivity.
The graph determines the function pointwise.

Given two such functions, `IsRegularLabelling.matching` obtains a
parameter over the second field by surjectivity at the label of the
first one. The two depth tests give equivalence of integrality. This
compares regular parameters without comparing their complete valuation
rings or asserting equality of orbital integrals.
