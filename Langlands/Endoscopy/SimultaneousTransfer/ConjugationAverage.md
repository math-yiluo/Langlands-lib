# Compact averaging with fixed source class

The right twisted action $c_g(x)=g^{-1}x\alpha(g)$ on rational points
gives a left action on Schwartz–Bruhat tests. `SourceSpace.conjAction`
uses
$$
  (\rho(g)f)(x)=\omega(g) f(c_g(x)).
$$
The character cancels the inverse factor in `classOf_pullConj`, so
`classOf_conjAction` fixes the normalized source orbital class. The
weight comes from Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue* I.2.1, p. 28 and I.2.4, p. 34. This construction is an
auxiliary deduction for the nonarchimedean transfer of I.4.11(i),
pp. 95–96.

`smooth_conjAction` uses joint continuity of twisted conjugation and
local constancy of the test to obtain a neighborhood of the identity
on which the pullback agrees with the original test throughout its
compact support. The continuous complex character is locally constant
as well. Choose an open subgroup inside both neighborhoods. Applying
the support argument to the inverse element gives the same equality
off the support, proving smoothness.

For any compact subgroup $K$, `conjAverage` uses `Compact.normalizedAverage`
to project onto the $K$-fixed tests for $\rho$. The mean is over a finite
orbit in this smooth representation. In particular $K$ need not be open,
and $\omega$ may be nontrivial on it. Applying the source class map gives
the original class since that map is constant on the orbit. Evaluation
at any $x$ whose $K$-orbit misses the support gives zero for the same
reason. Finally, if some $g\in K$ fixes $x$ with $\omega(g)\ne 1$, every
fixed test vanishes at $x$ by the displayed formula. This applies to the
average of every source test.
