# Continuing same-Levi operators from an open set

`OpenSetContinuationStatement` is a derived criterion for the p-adic
continuation input to AGIKMS, arXiv:2410.13504v3, §1.7, Proposition 1.7.2
and Appendix A.6, pp. 151–156. The common-Levi operators there enter the
normalization as meromorphic families. This criterion isolates the passage
from a numerator formula on the domain of integration to such families.
The archimedean case is separate.

Let $G$ be a locally compact nonarchimedean group, $M$ a subgroup, and
$S$ a set of parabolic decompositions with Levi $M$. Use the twists
$\pi_s$ of `unramifiedTwist π H q` for a complex representation $\pi$ of
$M$, a homomorphism $H:M\to\mathbb Z^\iota$, a real $q$ and
$s\in\mathbb C^\iota$ with $\iota$ finite. Fix a subgroup $K$ and assume
`P.HeightData K H` for every $P\in S$. Thus $K$ is compact open, $G=PK$
and $H$ vanishes on the Levi projections of $P\cap K$ for these $P$.
Fix measurable structures and measures $\mu_{P,Q}$ on
$(N_P\cap N_Q)\backslash N_Q$ for all ordered pairs with Levi $M$.

For each $P,Q\in S$, assume there is a nonempty open set $C$ on which
intertwining maps $A_s:I_P(\pi_s)\to I_Q(\pi_s)$ realize the integral
for $\mu_{P,Q}$ on all sections and at every point, in the sense of
`LeviParabolic.Realizes`. Assume an entire scalar denominator $D$
nonvanishing on $C$. For every input family $f_s$ constant on restriction
to $K$, require

$$
  D(s)\,(A_s f_s)|_K=\sum_{i=1}^n a_i(s)v_i\qquad(s\in C)
$$

with entire scalar functions $a_i$ and fixed functions $v_i:K\to V$.
Here $C,D$ can depend on the pair and $n,a_i,v_i$ can also depend on
the input. The $v_i$ need no equivariance. There are no input operators
outside $C$.

The conclusion gives a `SameLeviFamily` for each $s$, satisfying both
`MeromorphicOn` in the $K$ picture and `RealizesOn` for $\mu$ on $S$.
In particular the cleared expansion away from the zero set of the
denominator uses actual flat output sections. The conclusion imposes no
value at a pole.

The criterion comes from identifying all compact pictures with the
fiber at zero by `unramifiedFlat` and Iwasawa decomposition. Projecting
the fixed functions there yields candidate numerators. Right translation
of a flat section has a finite expansion because the Iwasawa height takes
only finitely many values on each translate of $K$. The identity theorem
on scalar linear tests can therefore propagate linearity and intertwining
from $C$. Establishing convergence and the numerator formulas on the
initial open sets remains a separate input.
