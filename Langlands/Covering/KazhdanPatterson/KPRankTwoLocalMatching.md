# Local transfer of covering tests in rank two

`KPRankTwoLocalMatchingStatement` concerns even positive $n$, a characteristic-zero
nonarchimedean local field $F$ containing a primitive $n$-th root of unity,
and the rank-two cover with twist zero. The Hilbert pairing $H$ is the inverse
of the arithmetic pairing. The Steinberg kernel is central and its character
sends the torus defects to $H^{-1}$. Use the topology of the given local
splitting data and a faithful coefficient character $\epsilon$.

For a linear test $f$ and a covering test $\tilde f$, `KPRankTwoMatching`
uses the function

$$
 P\tilde f(y)=\frac1n\sum_{z\in\mu_n(F)}\epsilon(z)\tilde f(zy).
$$

Here $z$ acts by the coefficient inclusion. This is the anti-genuine
projection in the stated field setting. For every $x$ with $x^n$ regular
semisimple the required [orbital identity](KPHeckeIntegralStatement.md) is

$$
 \Delta(x^n)\Phi(x^*,P\tilde f)=\Delta(x)\Phi(x,f)
$$

with the same regular right-invariant measure on the centralizer quotient.
The star image is `kpTwistedStarMap` at twist zero.

Given a [character lift](KPCharacterLift.md) from $\tilde\tau$ to $\tau$
and arbitrary Haar measures on the two groups, there should exist a
nonzero complex number $d$ such that **every** Schwartz–Bruhat test
$\tilde f$ admits a matching Schwartz–Bruhat test $f$ satisfying

$$
 \Theta_\tau(f)=d\,\Theta_{\tilde\tau}(\tilde f).
$$

The factor can depend on the pair and the measures. The statement only
requires this equality for a choice of match for each test.

## Origin

The model is Y. Z. Flicker, *Automorphic forms on covering groups of
GL(2)*, Invent. Math. 57 (1980), §1.2, Lemma 3 on p. 131, and §5.0,
Definition 1 and the equivalent trace formulation on p. 172. The first
provides the direction of transfer from covering orbital integrals to
linear ones. The second motivates the character condition on the transferred
test. This is a derived formulation with compactly supported tests on the
full groups, the Library's star map and Weyl factors, coefficient projection
and an unspecified Haar scale. It requires justifying these conventions,
including the even-degree sign, and passing from the regular character
relation to the integrated relation. The module states this input without
proving it.
