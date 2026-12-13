# Orbital transfer in rank two

`KPRankTwoOrbitalTransferStatement` asks for transfer from the covering group to the linear group independently of any representations. It uses the even degree, characteristic-zero nonarchimedean local field, primitive root of unity, Steinberg data, inverse Hilbert pairing, twist zero, local splitting data and faithful coefficient character of [local matching](KPRankTwoLocalMatching.md).

For every Schwartz–Bruhat function $\tilde f$ on the cover there should be a Schwartz–Bruhat function $f$ on the linear group with `KPRankTwoMatching`. Thus for every $x$ with $x^n$ regular semisimple and every regular right-invariant measure on the centralizer quotient,

$$
\Delta(x)\Phi(x,f)=\Delta(x^n)\Phi(x^*,P\tilde f).
$$

Here $P$ averages over the coefficients with weight $\epsilon(z)/n$ and $x^*$ is `kpTwistedStarMap` at twist zero. The same $f$ works for all these elements and measures.

This is the geometric input motivated by Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, Invent. Math. 57 (1980), §1.2, Lemma 3, p. 131, in the direction from the cover to the linear group. The formulation uses the full groups and the Library’s sign convention. In particular the behaviour near elements with singular power matters even though the equation is imposed only at regular powers. See Flicker's discussion of the nonsplit torus in §1.3, pp. 132–134. This module states the transfer without a trace comparison.
