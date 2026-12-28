# The normalized action trace at a rational point

Work over one field $K$ of positive characteristic different from ℓ.
Let $P\to S$ be smooth of relative dimension $d$ and $X\to S$ proper,
with separated finite type schemes over $K$. The two pairs $(p,q)$
and $(p,m)$ exhibit the same $Z$ as $P\times_S X$. A geometric action
endomorphism compares these presentations on the pullback of the compact
image of $X$. Its integral is a cap on $S$.

At a $K$-point $r$ give the parameter fibre $P_0$ and the proper fibre
$M$. Suppose a proper smooth group $G$ of relative dimension $e$ acts
on $M$ and a map $G\to P_0$ makes the action agree with $m$ on all test
schemes. `TraceComparisonStatement` says that pulling the cap back along
any factorization of $r$ through a Noetherian scheme realizes the normalized
action trace for $G$ on $M$ in the sense of `RealizesActionTrace`.
This asserts a formula for every degree-one homology class on the proper
group, with the same representative acting in every degree of the fibre.
The hypothesis concerns only the map of parameters and compatibility with
the action. It does not require a translation cover or an identification
of the two groups' dimensions.

The comparison is derived from Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.4.2 on the smooth action trace (printed p. 117),
the restriction in the proof of Corollary 7.5.4 (p. 124), and the local
cap construction in §7.6 (pp. 125–126). Base change gives the geometric
integral on the fibre. Restriction along the parameter map and the
change from projection to action coordinates then give the proper action
trace. The intervening scheme allows the local base and the closed point
to be used in two separate pullbacks.
