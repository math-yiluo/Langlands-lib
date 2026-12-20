# Twisted expansion from a bounded Fourier germ

`TwistedHoweStatement` is a sufficient criterion for the expansion on the fixed
Lie algebra in Varma, *On descent and the generic packet conjecture*, Definition
4.16 and Remark 4.18 (pp. 129–130), in the untwisted **auxiliary character** case
of Theorem 4.23 (p. 132). The group automorphism $\theta$ can be nontrivial.
The criterion uses the finite-dimensional restriction argument of
`Tempered.HoweGermStatement` for a single descended distribution.

Let $P$ be the tensor pushforward for twisted conjugation on an invariant open
piece of $H$ as in `IsTwistedPush`. The map $\iota:H\to G$ takes values fixed
by $\theta$. Assume the distribution $\Theta$ on $G$ kills the twisted
conjugation differences. For **one** mass-one test $v$ on $G$ assume that, on
sufficiently small tests $\varphi$ in a chart $e$ from $Y$ to $H$,

$$\Theta(P(v,e_*\varphi))=Q(T\varphi),$$

where $T$ is the Fourier transform for the specified pairing, character and
measure. Here $Q$ is $H$-invariant and supported in the closure of the
saturation of some compact set $K$. Its square dilates along a sequence
$t_n\to0$ must lie, **after restriction** to tests invariant by translations
by the annihilator of a fixed zero neighborhood, in a common finite-dimensional
space. We require `InvariantFiber` for the given invariant map $\chi$, including
finite orbit data on $\chi^{-1}(\chi(0))$ and the square homogeneities.

There are then coefficients for the specified regular and lower distributions
such that `TwistedGerm` holds with `tensorLift e P u` for **every** mass-one
$u$. The old coefficients in `D` are unused. This supplies the local expansion
input to `TwistedNormStatement` when the data are specialized to a twisted
character. It leaves the bounded Fourier germ, the restriction bound and the
orbit hypotheses to be established in that application. It does not assert
uniqueness of coefficients or identify a Whittaker multiplicity.
