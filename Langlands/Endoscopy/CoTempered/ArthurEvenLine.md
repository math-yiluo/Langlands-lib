# The even orthogonal comparison in Weyl coordinates

`ArthurEvenLineStatement` applies `ArthurEvenMeasureStatement` to the
regular lines in the reduction for AGIKMS §6.2. Give the full group its
standard parabolic $D$ at $s$ and the special group its standard parabolic
$E$ at `stableFlag s`. Assume the full parabolic decompositions, and use
the same self-dual Haar measure in the two Arthur measures. The assertion
applies when the full representative is special or the flag has no wing or
has last cut $m$ in dimension $2m+2$.

For the inclusion $j$, choose a special lift $v$ and $b\in M_D$ with
$j(v)=bw$. The corrected homomorphism $J(y)=b^{-1}j(y)b$ is continuous,
carries the special radical into the full one, and satisfies
$w^{-1}=bJ(v^{-1})$. There is a homeomorphism $\iota$ of Weyl domains
carrying the class of $n$ to the class of $J(n)$.

Take section data $C,B$ for $w,v$ whose quotient measures are Borel and
agree on all sets with the prescribed full and special Arthur measures,
respectively. With $t_w,t_v$ the conjugation maps from the same-Levi to
the Weyl quotients, $t_w^{-1}\iota t_v$ preserves these measures. Thus
`MultiplierTest` suffices for `MatchesWeyl`, including the prescribed
scalars and the entire multiplier equal to one at zero. If $J$ also
identifies membership in the compact levels on the radical, calibration
of the special line at any given mass implies calibration of the full line
at that mass. The analytic multiplier and the compact membership condition
are independent inputs to the two implications.
