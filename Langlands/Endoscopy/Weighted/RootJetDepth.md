# Distinguishing Weyl twists by root valuations

For a vector $X$ in the split toral Lie algebra and an extended real
additive valuation $v$, `RootJetDepth` at $n$ means
$v(X(\alpha))<n$ for every ambient root $\alpha$. For regular $X$ this
holds for all sufficiently large natural numbers $n$, since there are
only finitely many roots. When $Y$ satisfies
$v(Y(\chi)-X(\chi))\ge n$ on all characters, the strict inequality and
the ultrametric inequality give equality of the individual root valuations
at $Y$ and $X$. In particular $Y$ is regular.

For the group conclusions assume that every divisor of the Weyl group
order has valuation zero. `weyl_orders` verifies this over a finite
constant field when the Weyl group order is invertible in the value
field of the toral vector.

`free` is a quantitative form of `toralRegular_free`. Suppose a Levi
Weyl element $w$ satisfies $v(X(w\chi)-X(\chi))\ge n$ identically. Lift
it to the ambient Weyl group. By telescoping, every power satisfies the
same bound. For a nonidentity lift of order $d$,
`Langlands.Ngo.exists_root_sum_pow_smul_eq_zero` gives a root $\alpha$
whose sum over the $d$ powers is zero. Adding the corresponding differences
shows $v(d X(\alpha))\ge n$, contrary to the two bounds. Thus $w=1$.
Comparing two close representatives in the same orbit now gives `unique`.

Finally let $s$ preserve the valuation and be additive. Suppose $a,b$ are
Levi Weyl elements and $r$ is a lattice automorphism with
$X(ar\chi)=s(X(\chi))$ and $Y(br\chi)=s(Y(\chi))$. Combining the bounds
at $\chi$ and at $br\chi$ shows that $X(ar\chi)-X(br\chi)$ has valuation
at least $n$. Changing variables by $br$ and applying `free` to $ab^{-1}$
proves `twist`, namely $a=b$. The bound is independent of $s$ and $r$.
