# Unitary trace estimates modulo central heights

In Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
printed pp. 56–57, the unnumbered local virtual character expansion
is reduced to tempered elliptic terms with prescribed $Z_v$-character.
The identity on p. 57 from Corollary 3.2 writes
$\varepsilon_M={}^c\varepsilon_M-\kappa$ with
$\kappa={}^c\theta_M^{\mathcal E}-{}^c\theta_M$.
Here that sign is encoded by the condition that $x+\kappa$ is in the
range of `centralCompactToCentral`, as in `centralEpsilon_construction`.
The following is a conditional deduction of the local estimate using
these two inputs and estimates for $\kappa$.

## Matching characters

`matchingForms` retains exactly the members $T$ of the specified family
satisfying $T([\ell_z f])=\zeta(z)T([f])$ on compact tests.
`descent_matching` assumes an expansion of a distribution $U$ in the
span of `virtualFamily`, a unitary character of the full centre for $U$,
and the given character law on $Z$ for $U$. First select generators
with that full central character by `span_inf_centralSpace`. Since
$Z$ lies in the centre, the retained generators are eigenvectors also
for $Z$. Apply the same lemma for the prescribed restriction. This
argument works even for $U=0$.

The real height twists of the retained tempered terms are trivial by
`realHeightTwist_eq_of_unitary`, using the hypothesis that a positive
multiple of each linear height comes from the full centre. Thus the
untwisted terms already have the prescribed character. Applying
`descent_of_virtualFamily` to this smaller family gives an orbital form
representing $U$, in the sum of the span of the matching forms and the
annihilator of `inducedKernel`. This proof uses the expansion as an
input and does not establish the classification of its generators.

## The quotient estimate

`centralClassCoefficient` applies $T$ to ordinary compact slices at
the heights selected by a section $s$ of the projection onto quotient
coordinates $Q$. On representatives it agrees with `quotientCoefficient`
for the corresponding distribution. All compact test values retain
the Haar coordinates of the orbital chart. `centralClassCoefficient_finite`
lifts a class in the compact range to a representative compact modulo
$Z$ and applies `finite_quotientCoefficient`.

In `rapid_central_difference`, cuspidality and locally constant class
heights put each ordinary slice of $x$ in `inducedKernel`. One can obtain
this cuspidality from `isCuspidalOn_of_central` under the germ compatibility
there. The annihilator part of the form therefore contributes zero.
For the other part, finite support suffices on $x+\kappa$, and linearity
extends rapid decay on $\kappa$ from generators to their span. Subtracting
gives decay on $x$.

Finally `distribution_translate` proves the required translation law
for an actual admissible representation with scalar $Z$-action, by
left translation of the integrated action and linearity of the trace.
`rapid_central_unitary` combines this with `distribution_unitary` for
an irreducible unitarizable representation. Its conclusion is rapid
decay in the seminorm on the specified quotient coordinates. For the
canonical quotient by `centralPeriods` one can take the quotient norm.
The estimate for $\kappa$ is required only for the matching members of
the input tempered family at the selected heights. For those members
and for the character itself, `quotientCoefficient_eq` gives independence
of the section.
