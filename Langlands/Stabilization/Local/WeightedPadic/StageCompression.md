# Restricting a chamber trace under induction in stages

`StageCompressionStatement` separates the comparison of the integrated
operator from the comparison of standard intertwiners for the induced
family in `DescentGeometry.Blocks`. It is a finite dimensional step in
the descent formula of Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §5.4(iv). The formulation with fixed spaces
and independent Haar scales is an internal reduction.

Let $N\subset M\subset G$ be the nested Levis. Fix an inner model of
$\pi$ as the normalized induction of $\tau_\nu$ from $N$ to $M$.
Assume full height lattices and an admissible character of $G$.
Given a compression of the integrated test for induction from $N$ and
an outer weight block for $\pi$ at the same level, there is a linear
isomorphism $i$ from the outer block to the composite block. On the
common compact subgroup it evaluates the inner section at the identity.
The integrated outer action at zero factors through its block and the
two compressed test operators are conjugate by $i$. These conclusions
do not require regularity at either specific parameter.

For the chamber comparison assume in addition that zero and $\nu$
belong to the respective regular sets and that `StageOperators` holds.
For each outer chamber $T$ this condition asks for one finer chamber
$U\supseteq T$ and a map $j$ of the corresponding target spaces such
that, near zero,

$$
j J_T(\ell)=c J_U(\operatorname{ext}\ell)i,\qquad
i J'_T(\ell)=c' J'_U(\operatorname{ext}\ell)j.
$$

Here the centers of the shifts are zero on the left and $\nu$ on the
right. The nonzero constants may depend on the chamber. Under these
hypotheses the outer compression compares with the induced family of
raw composite traces in the sense of `Compression.Compares`. The
statement leaves the standard integral identities and the existence
of blocks regular at the specified parameters as hypotheses.
