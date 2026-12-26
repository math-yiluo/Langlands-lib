# Normalized orbital values on a torus

Let the global group have one component, a torus, and give the
distribution basis a `RegularNormalization`. This uses the ordinary
orbital ratios and stable sums of Arthur, *A stable trace formula I.
General expansions*, §1, pp. 18–19 and 21, (1.4) and (1.6).

## From the quotient integral to evaluation

At any point $p$ of the central height domain, let $c_p$ be its ordinary
orbit and let $d_p$ be the corresponding invariant basis index.
`torus_ratio` proves the existence of a unit $b_p$ such that
$$
   f_G(d_p)= b_p f(p)
$$
for all tests. The chosen lift in the regular normalization may differ
from $p$. Since conjugation is trivial, this difference is a central
translation by some $z$, and the value at the chosen lift is
$\zeta(z)^{-1} f(p)$. The orbit integrand is constant on the centralizer
quotient. If its measure is $\nu$ and its ratio to the invariant
coordinate is $a$, the resulting factor is
$a^{-1}\nu(\mathrm{univ})_{\mathbb R}\zeta(z)^{-1}$, with the mass
converted to a real number as in the Bochner integral. The invariant
basis vector is nonzero, so this scalar is nonzero. This also rules out
an infinite mass, whose real conversion would vanish.

`torusFactor` chooses this unit. The linear map `torusReconstruct`
sends a coordinate family $\phi$ to the function
$p\mapsto b_p^{-1}\phi(d_p)$. On the image of invariant evaluation it
recovers the original test. An arbitrary coordinate family need not
give a test in the prescribed space.

## Stable kernel and trace

The regular stable class of $c_p$ has only one ordinary orbit. By the
kernel characterization of `RegularNormalization`, a stably null test
has $f_G(d_p)=0$ for every $p$. Dividing by $b_p$ shows that the test
vanishes on the entire height domain. Thus `stablyNull_of_torus` proves
that the stably null subspace is zero.

`hatStable_of_torus_normalization` applies this conclusion to the torus
case of the Levi trace in *A stable trace formula III*, Corollary 3.3.
Under the invariant expansion, the stable trace of any stable coordinate
family with a cuspidal representative is the sum of its coordinates
against the stable coefficients in the orbital range.
