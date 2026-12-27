# The two limits in the translated comparison

`PeakPassage.Statement` treats the passage from the translated spectral
comparison to equality at one infinitesimal character in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.2, p. 1230,
(2)–(3) through Fourier inversion. The form of the Levi integrals comes
from X.7.1, pp. 1227–1228, corollary. The initial absolute integral bound
is the input from X.7.3, p. 1231.

Assume the stated peak, frequency regularity, modulation, compact spectrum,
ambient Fourier and discrete decomposition results. Fix the realized ambient
distribution and endoscopic data, with the discrete counts and matching
stable tests satisfying the indicated frequency estimates. The initial
family $g(p)$ consists of height modulations of one compact test which is
the unit outside the displayed places. A test set containing this family
admits separating multipliers.

At each central translate $X$ take an almost compact Levi test $h_X$
satisfying `LeviPeak.Absolute`. Assume one set of labels contains the
supports at all translates. On this set the ambient infinitesimal
characters $\xi_j(q)$ have the stated nonconstant imaginary shifts,
Hermitian property and common bound on their initial real parts.

For a Hermitian target $\nu$ there is a single admissible multiplier $m$
with $m(\nu)=1$ and a realization of its iterates in the given test set.
`Iterates` specifies the operator action beginning at each $g(p)$.
No compatibility of later iterates with height modulation is required.
For any such realization the ambient differences are continuous and
integrable at each step. They converge pointwise to the difference at
$\nu$. On the Levi side the powers of $m(\xi_j(q))$ tend to zero almost
everywhere for each active label.

Assume measurability of the weighted Levi integrands. Their absolute
integrals are summable over labels at each step, and the sum of the
integrals tends to zero. If the inverse Fourier transform of the ambient
difference at every $X$ and step equals a fixed scalar times this sum,
the two infinitesimal traces agree at every $g(p)$, including $g(0)$.
This last hypothesis is the translated comparison after substitution of
(3). Establishing it for a specific geometric comparison and separating
the outside Hecke characters are separate steps.
