# Rational generation by a Levi and the ambient covering image

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
p. 145, compares the double quotients for $R$ and $G$ before applying
the descent formula in §5.4 (5), p. 154. `LeviCoverGenerationStatement`
isolates the group identities in that comparison. They make sense over
an arbitrary field $F$.

Write $J:C(F)\to G(F)$ for the map from the simply connected cover
of the derived group of a connected reductive $G$. Let $i:R\to G$
represent the centralizer of a split subtorus, and write $r=i(F)$.
Let $j:P\to C$ be the closed inclusion of its preimage, with
$f:P\to R$ the restriction of the covering map. The commutative square
and equality of subgroup functors specify the preimage on all tests.
The assertion is that $J(C(F))$ is normal and
$$
  f(P(F)) = r^{-1}(J(C(F))),\qquad
  G(F) = J(C(F))\,r(R(F)).
$$
The latter formula is also given as `GeneratesModuloCover`, the
generation condition for partitioning the covering orbits.

The first equality follows by evaluating the square and the preimage
condition on $F$. Normality follows from lifting commutators through
the derived cover. For the product formula one can enlarge the split
subtorus to a maximal split torus $S$. Its centralizer lies in $R$,
so the product formula for the minimal Levi $Z_G(S)$ suffices. This
argument avoids a quasi-splitness hypothesis.
