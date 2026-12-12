# Selection of limiting Rayleigh moments

For a symmetric operator $T$ at a unit vector $v$, consider the first three
moments $a,b,c$. Expanding the Rayleigh quotient at $v+sTv$ with real $s$
gives `Langlands.Analysis.rayleighMomentQuotient`,
\[
  \frac{a+2sb+s^2c}{1+2sa+s^2b}.
\]
This elementary calculation motivates an auxiliary selection argument for
approximate eigenvectors. The formal hypotheses only involve scalar functions.

`exists_rayleighMoment_refinement` starts with three eventually bounded real
functions $A,B,C$ along a nontrivial filter. For every joint limit $a,b,c$
on a finer nontrivial filter, assume the quotient above is a cluster value of
$A$ on the original filter whenever the denominator is positive. Then on some
finer nontrivial filter $A$ tends to its original upper limit and $B$ tends
to the square of that limit.

The proof uses `MapClusterPt.limsup` three times, each time passing to a
finer filter realizing the upper limit of one more function. The cluster
value hypothesis now bounds the quotient by $a$. Near zero the denominator
is positive. Subtracting $a$ times the denominator from the numerator gives
a polynomial with a local maximum at zero. Its derivative there is
$2(b-a^2)$, so `IsLocalMax.hasDerivAt_eq_zero` gives the desired relation.
