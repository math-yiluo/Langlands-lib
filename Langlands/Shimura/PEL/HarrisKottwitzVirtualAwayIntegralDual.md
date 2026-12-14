# Integral Weil duality away from a modulus

The polarization comparison in Kottwitz, *Points on some Shimura varieties
over finite fields* (1992), §18, Lemma 18.1, pp. 439–440, uses the Weil
pairing on rational Tate modules. This module establishes the integral
duality needed before inverting denominators.

Let $A$ be an abelian scheme of relative dimension $g$ over the spectrum
of an algebraically closed field. Suppose all positive levels coprime to
$p$ are invertible on the base. At an algebraically closed point,
`VirtualAway.integralDuality` identifies the integral away Tate group of
the chosen dual with the group of additive maps from the integral away
Tate group of $A$ to the integral away Tate twist. The equivalence sends
$y$ to $x\mapsto e(x,y)$ for the actual Weil pairing.

At level $n$ the pairing is injective in the second variable by geometric
finite Weil nondegeneracy. The chosen dual has dimension $g$, hence its
$n$-torsion has order $n^{2g}$. The first torsion group is free of rank
$2g$ over $\mathbf Z/n$. An additive character is determined by the
values on a basis, with at most $n$ choices per value in the roots of
unity. The bound proves bijectivity at this level.

Evaluation identifies the quotient of the integral Tate group by its
$n$-fold multiples with the actual torsion group. Thus a functional with
values in the integral twist gives a finite character at each retained
level. Uniqueness of the finite representatives and compatibility of the
Weil pairing with transition maps give coherence, since every finite
first argument lifts to an integral vector. The resulting dual Tate
vector represents the original functional and is unique coordinatewise.
