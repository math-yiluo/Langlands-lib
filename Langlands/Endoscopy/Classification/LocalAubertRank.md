# Support ranks in packet induction and derivatives

This module derives the numerical part of a branching comparison from a geometric relation between supporting Levis. The application is to the support sign of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §4.4, pp. 88–89 and its use in §5.4, pp. 102–103. The formulation using restriction of rational characters is internal.

## Independence of the supporting standard Levi

Let $D$ be a rational chart over a nonarchimedean local field $k$, with topological isomorphism $e:G(k)\to L$. If the pullback of the packet representative of $\pi$ lies in the two cuspidal series for $M_I$ and $M_J$, the rational cuspidal support association theorem produces an association of the two root subsets. The corresponding Weyl action gives $|I|=|J|$. When the distinguished subgroup is all of $L$, the model rank is therefore
$$
 r(\pi)=\operatorname{rank}X_k^*(M_I)
$$
for any such $I$. Indeed, `atGroup_rank_of_series` compares $I$ to the chosen support and uses the calculation of the exponent in `LocalRationalAubert`. For the whole set of simple roots this gives the ambient split-center rank.

## The rank change

`LeviRestriction M N d` consists of group scheme morphisms $i:N\to M$ and $p:M\to N$ with $p\circ i=1_N$, and a basis indexed by $\mathrm{Fin}\ d$ of the kernel of the rationalized restriction
$$
  i^*:\mathbb Q\otimes_{\mathbb Z}X_k^*(M)\longrightarrow
       \mathbb Q\otimes_{\mathbb Z}X_k^*(N).
$$
On pure tensors the character restriction laws give $i^*p^*=1$. Additivity extends this to all tensors, so $i^*$ is surjective. For connected reductive $M$, finite dimensionality and rank-nullity give $\operatorname{rank} X_k^*(M)=d+\operatorname{rank} X_k^*(N)$.

`PacketTable.Operators.rank` reads the rank from the same model that supplies the dual label. For a family with the corresponding duality, `entry_sign` identifies the sign of every old packet occurrence with $(-1)^r$. `Supports` records a standard Levi from an actual cuspidal series on a connected group. For a full even orthogonal group it requires an irreducible constituent of the restriction to the distinguished subgroup, an identification of that subgroup with a rational group, and agreement of the full model rank with the rank of that constituent. It uses the constituent's supporting Levi.

`SupportStep` combines two such supports with a `LeviRestriction`. The preceding calculation gives the rank change $d$. Thus `induction_drop` gives the change $d$ on each positive real induction coefficient provided this geometric comparison is supplied there. For `derivative_drop` the hypothesis is the corresponding comparison with $d=1$ on each positive first derivative coefficient. Constructing these supporting Levis and the restriction data for specific branching operations remains a separate premise.
