# The χ-data isomorphism of Weil forms

`Langlands.Endoscopy.Cover.leviWeilTwist` proves
[`LeviWeilTwistStatement`](WeilTwist.md). The model is T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Corollary 6.2.2
(p. 1281) and Fact 6.4.4 (p. 1284), with Lemma 3.4.4, Definition 3.4.5 and
Lemmas 3.4.7–3.4.8 (pp. 1244–1246), `kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
The signed datum, its Tits system, the Artin family and the split dual
extension are inputs. The argument works for any intertwining map $f$ as
in the statement, even when the induced map to the dual centre has a kernel.

## From a cochain to a continuous isomorphism

Write $i:B\to E$ and $\pi:E\to W$ for the original extension maps. Let
$c$ be `analyticPull f` followed by `A.center`, and write ${}^w a$ for the
action of $q(w)$. Evaluate all two-cocycles below on $(q(w),q(v))$.
The key observation in `LeviWeilTwist.pullTransition` is that a continuous
cochain $a$ satisfying

$$
a(wv)t(w,v)=t'(w,v)\bigl(a(w)\,{}^w a(v)\bigr)
$$

induces the same identity for `adjointCocycle f t` and `adjointCocycle f t'`.
Indeed, `analyticPull f` preserves products and commutes with the action by
`analyticPull_smul`. Its value on a factor is the factor of the pulled-back
cocycle by definition. [The transition in `CoveredLGroup.law`](../CoveredLGroupProof.md)
therefore gives a continuous group isomorphism of the twists. On underlying
elements it sends $y$ to $i(c(a(\pi y)))y$. It fixes the kernel and induces
the identity on $W$.

For $t=1$ the transition equation is exactly `ParameterCochain` for $t'$,
using commutativity in the analytic dual. `LeviWeilTwist.ofParameter`
identifies $E$ with the twist by the image of $1$ via the inverse of
`CoveredLGroup.forget`. This homeomorphism preserves multiplication since
the extra factor is $1$. Composing gives the desired map out of $E$.

## Applying the χ-data formulas

[`ChiParameterProof.nonempty_weilChoice`](../ChiParameterProof.md) supplies
Weil representatives using surjectivity of $q$. For every choice $H$, gauge
$p$ and continuous χ-data, `continuous_chiParameter` and `chiParameter_mul`
give a continuous cochain $r$ with

$$
r(wv)=r(w)\,{}^w r(v)\,t_p(w,v).
$$

Here $t_p$ is the factor of `P.cocycle p`. By `P.lCocycle_eq` and
`D.analyticTits_eq` it is a product of signs, so `D.signProduct_inv` gives
$t_p^{-1}=t_p$. Thus $r(w)\,{}^w r(v)=r(wv)t_p(w,v)$, the differential
formula of Corollary 6.2.2. Applying `ofParameter` to the first equation
and choosing the resulting isomorphisms simultaneously gives
$\tau_{p,H,\chi}(x)=i(c(r(w)))x$ in underlying coordinates for $w=\pi x$.
In split coordinates $x=i(m)\,A.\mathrm{splitting}(w)$, centrality in $B$
puts the first coordinate in the order $m\,c(r(w))$ of Fact 6.4.4.

## Changes of choices and characters

For gauges $p,p'$ set $s(w)=D.\mathrm{gaugeChange}(p,p',q(w))$. This map
is continuous since the finite Galois group is discrete.
[`P.differential`](../TitsSystemProof.md) is the transition equation for
$s,t_p,t_{p'}$, after commuting factors. Applying `pullTransition` gives a
single transition $e$ independent of the representatives and characters.
The underlying multiplier of $e\circ\tau_{p,H,\chi}$ is $i(c(r(w)s(w)))$
because the first isomorphism preserves the projection.

For new representatives $H'$, `chiParameter_change` writes the new cochain
at $p'$ as $z(r(w)s(w))\,{}^w(z^{-1})$ for a fixed $z$ in the analytic dual.
The lemma `val_conjugate` realizes this formula by conjugation in the target
twist by the image of $c(z)$. Indeed, multiplication on either side by a
kernel element has trivial extra factor by normalization. Moving the right
factor $i(c(z^{-1}))$ past $x$ then uses `A.action` and `analyticPull_smul`.

Finally `chiParameter_mul_data` gives $r_{\chi\zeta}(w)=r_\chi(w)B_\zeta(w)$,
where $B_\zeta$ is `H.product art ζ`. Commuting the two factors in the analytic
dual and using normalization again gives left multiplication by the kernel
image of $c(B_\zeta(w))$. This calculation uses the product formula alone,
so the ζ-data and continuity hypotheses need no further application here.
