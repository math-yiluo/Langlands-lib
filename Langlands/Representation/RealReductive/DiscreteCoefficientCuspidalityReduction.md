# Cuspidality from coefficient decay and vanishing of constant terms

`discreteCoefficientCuspidalityReduction` proves the reduction for an inner-type
real reductive group with $G={}^0G$. The two inputs are order-zero decay for
square-integrable coefficients and a constant-term theorem for functions finite
under the enveloping-algebra centre. This follows the argument for the discrete
series in Wallach, *Real Reductive Groups I* (1988), §7.7.1, printed p. 259,
using the cusp condition of §7.2.2, printed p. 233.

## Schwartz estimates

The split component is trivial by fullness and inner type. Thus the trivial
character supplies the scalar action required for admissibility and for
`discreteSeriesInfinitesimalCharacterReduction`. The latter uses
`irreducibleAdmissibleCharacters` and gives a differential action with an
infinitesimal character. Admissibility identifies the compact-finite vectors
with the Harish-Chandra space.

For any two vectors in this space the ordinary coefficient is square integrable
for the given Haar measure by the discrete-series hypothesis. The infinitesimal
character gives centre finiteness of the vector on which the group acts.
Unitarity on the zero group implies invariance of the inner product under the
maximal compact subgroup. These facts give all the hypotheses of the assumed
coefficient estimate for any such pair. Fixing Iwasawa coordinates,
`schwartzSpace_inverseCoefficient_of_decay` applies this estimate also to the
vectors obtained by differentiation, proving Schwartz membership.

## Vanishing for every translate

With the inner product linear in its second variable, set
$f(g)=\langle y,\pi(g)x\rangle$. The infinitesimal character gives centre
finiteness of $f$, and the order-zero seminorm bounds give rapid decay relative
to $\Xi$. For arbitrary $a,b\in G$, the function $g\mapsto f(agb)$ remains
centre finite. The compact translation bound with singleton sets $\{a\}$ and
$\{b\}$ gives the same kind of decay. Fullness puts every $agb$ in the zero
group.

For a parabolic pair with nonzero nilradical, its regular element belongs to
`splitZeroPart` by fullness. If this element were zero, no root could take a
strictly positive value on it. The supremum defining the nilradical would then
be bottom. This provides a nonzero direction for the constant-term theorem.
Apply that theorem with `constantTermXiEstimate` to the translated function at
$m=1$ and $Y=0$. The nilradical translate at these parameters is just $n$, so
$n\mapsto f(anb)$ is integrable with integral zero for the given nilradical
Haar measure.

Finally unitarity gives $\langle x,\pi(g^{-1})y\rangle=\overline{f(g)}$.
Complex conjugation is continuous and real linear, hence preserves integrability
and commutes with the integral. This gives both conclusions for the inverse
coefficient with the specified vector order and for every choice of measures.
