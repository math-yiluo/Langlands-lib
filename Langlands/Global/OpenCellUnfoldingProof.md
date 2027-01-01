# Proof of double unfolding for a compact test

`Langlands.Global.OpenCell.double_unfolding` proves `UnfoldingStatement`.
Use $du$ and $dv$ unchanged throughout. In particular the pushforward
$j_*(dv|_T)$ has mass $dv(T)$.

## Bounds and real integrals

For compact $H,X\subset G$ and $h\in H$, $x'\in X$, the condition
$h^{-1}g x'a\in K$ forces $g\in H K\{a^{-1}\} X^{-1}$. A discrete
subgroup is closed here, so the preimage in $\Gamma$ of this compact
set is compact and discrete, hence finite. Its cardinality bounds the
periodized indicator uniformly (`test_bound`).

First take $H=\{h\}$ and $X=i(\overline S)$. The bound and $du(S)<\infty$
allow conversion of the inner real integral to the real value of a
nonnegative integral. The sum of indicators is jointly measurable in
$(h,x)$ by countability. Its nonnegative integral over $S$ is therefore
measurable in $h$ by s-finiteness. This permits the same conversion for
the outer integral and the substitution $h=j(y)$ using the definition of
the pushforward (`period_eq`). Now take $H=j(\overline T)$ to bound the
whole nonnegative double integral by a finite constant times $du(S)dv(T)$.
The domains need only be null measurable, since the bound holds almost
everywhere for the restricted measures.

## Reindexing

Move the countable sum over $\Gamma$ out through both nonnegative
integrals (`double_tsum`). For $g$ outside the image of $\varphi$ the
integrand vanishes everywhere by the support hypothesis. Injectivity thus
permits reindexing by $(t,l,d)$. The argument of the indicator becomes

$$
j(y)^{-1} j(l)^{-1} b(t) i(d) i(x) a = j(ly)^{-1} b(t) i(dx) a.
$$

For fixed $t$, integrate over $S$ and sum over $d$ to obtain the integral
over all of $U$. Similarly the sum over $l$ extends the integral over $T$
to $V$. In Lean, `translated_integral` applies the fundamental domain
formula in the reverse direction, starting with the full groups. Both
changes use only left invariance. Finally each resulting nonnegative
orbital integral is bounded by their finite sum, so `ENNReal.tsum_toReal_eq`
converts that sum to the asserted sum of real values.
