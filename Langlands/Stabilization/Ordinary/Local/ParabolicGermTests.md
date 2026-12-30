# Parabolic test restrictions and simultaneous cuspidal representatives

Arthur, *A stable trace formula III*, §3, pp. 27–28, defines
$\mathcal H^0$ by vanishing on central translates of the parabolic
unipotent labels and $\mathcal H^{00}$ by vanishing on all such
translates of unipotent labels. On pp. 31 and 36 the first restriction
removes induced terms in the top germ. `ParabolicGermTestsStatement`
expresses these restrictions on the orbital quotient and gives
a simultaneous interpolation consequence of clopen localization.

## Spanning hypotheses

Take a source space $X$ over a nonarchimedean local field of
characteristic zero, coherent measures, row laws and a finite
cover by proper Levi embeddings. Let $U_z$ be a family of germ
centres, $V_z$ the tests with vanishing regular germ at $U_z$,
$E$ the elliptic test subspace `X.elliptic`, and $W_z$ the
`parabolicFibre` at $U_z$ for this cover. The latter is the sum
of the images of the Levi germ duals by the transposed constant
terms, with parameters pulled back from the ambient group.
`Germs.locallyCuspidal` at $U_z$ means $V_z+E$.

Let $\mathrm{orb}(z,j)$ be functionals on the test quotient, and
assume that those with $j$ in the specified parabolic subset span
$W_z$ for each $z$. This is the `SpansInduced` condition of
`ParabolicTransfer` for the indicated Levi filters. In the ordinary
application the centres are the central translates and the labels
are an induction-compatible unipotent basis. Identifying these
labels and verifying the span are inputs. The statement also
applies to other families of centres with the same span property.

## Conclusions

The restricted space `localZero` equals $\bigcap_z(V_z+E)$.
Every test in it kills $W_z$. If the test also has vanishing
stable rows for a stable source $S$, it kills the sum of $W_z$
and the stable distributions for $S$ over the fibre of $U_z$.

Equivalently, a test $f$ belongs to `localZero` precisely when for
every finite set of indices there is **one** $g\in E$ with
$f-g\in V_z$ for all those indices, such that $g$ has vanishing
stable rows for every stable source for which $f$ does. The set
of indices can vary with the application. No simultaneous lift
at an infinite set of centres is asserted.

If all labels at $z$ span the full distribution space of $U_z$
for each $z$, then `localDoubleZero` is $\bigcap_z V_z$.
