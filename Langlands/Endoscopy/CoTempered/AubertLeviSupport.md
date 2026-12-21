# Detecting a constituent in an alternating sum

This module gives the finite-length argument for recovering an actual Jacquet constituent from a transported Aubert identity. It is a consequence of the Jordan–Hölder description of the Grothendieck group and linearity.

For a finite-length representation $A$ and an irreducible $Y$, `coeff_ne_zero_iff`
identifies nonvanishing of the coefficient of $[Y]$ in $[A]$ with occurrence of
$Y$ as a subquotient of $A$. The coefficient is the composition multiplicity
of $Y$, which is positive exactly on the support of the composition factors.

Suppose $e:L\to G$ is a topological group isomorphism and
$[A]=z\,e^*D[B]$, where $B$ has finite length, $z$ is an integer, and $D$
is the alternating operator for a finite family of parabolics with the
finite-length and exactness hypotheses of `ParabolicFiniteLength`.
In `detect_term`, pull an irreducible subquotient $Y$ of $A$ and $A$ itself
back along $e^{-1}$. This preserves irreducibility, subquotients and finite
length. The two pullbacks cancel on the Grothendieck group, giving
$$
[(e^{-1})^*A]=z\,D[B].
$$
The coefficient at $(e^{-1})^*Y$ is nonzero on the left, so it must already
be nonzero on $D[B]$. Now `alternatingConstituentExtraction` gives an
irreducible subquotient $X$ of $B$ and an index $I$ for which $(e^{-1})^*Y$
is a subquotient of the normalized term $i_I r_I X$. Only one such term is
needed, even when other contributions cancel in the sum.
