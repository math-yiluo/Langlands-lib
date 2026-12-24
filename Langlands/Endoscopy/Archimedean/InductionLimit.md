# Strong limits of changes of parabolic

Waldspurger, *La formule des traces locale tordue*, §§1.10–1.11 and
2.7–2.9, uses normalized unitary intertwiners to pass between parabolics
with common Levi. They enter the elliptic representations of
Mœglin–Waldspurger IV.1.2, p. 429. At a reducible induction the value of
an arbitrary unitary intertwiner can differ from a normalized one even
projectively. This module gives a criterion for identifying the projective
class by variation in the imaginary directions.

For a real linear form $\xi$ on the ambient algebra, `shiftExponent`
adds $it\xi|_{\mathfrak a_P}$ to $\nu$. This lets one vary two exponents
simultaneously, in particular when the split components agree.
`IsLimitIntertwiner` asks that $J$ intertwine the two given inductions
and that for every $\xi$ there be unitary intertwiners $U_t$ at the
shifted exponents for all real $t$, with

$$e_Q(t)^{-1}U_t e_P(t)x\longrightarrow Jx\qquad(t\to 0)$$

for each vector $x$. Here $e_P(t)$ and $e_Q(t)$ identify the Hilbert
spaces through restriction to the maximal compact subgroup.
`HasIrreducibleLine` requires one direction for which the source is
unitary irreducible arbitrarily close to zero, possibly at zero itself.

`InductionLimitStatement` asserts closure under identity, inverse, phase
and composition. Under `HasIrreducibleLine` two such intertwiners differ
by one circle scalar. This is a derived statement about strong convergence
and unitary Schur's lemma. It works for arbitrary inducing data. Existence
of normalized families, generic irreducibility for discrete series data,
and a coherent choice of phases are separate issues. In particular, the
criterion retains the projective ambiguity of a normalization.
