# Choice of a Weil-form isomorphism

`LeviWeilTwistStatement` gives the cochain identity used in Corollary 6.2.2
and the Weil-form isomorphism of Fact 6.4.4 in T. Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. 148 (2026),
pp. 1281 and 1284. Changes of choices use §§3.3–3.4, especially Lemma 3.4.7
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Work over a finite Galois extension $K/F$ with a continuous surjection
$q:W\to\mathrm{Gal}(K/F)$ and a stabilizer reciprocity family `D.IsArtinFamily`.
Take a signed datum $D$ on a commutative group scheme $T$, a Tits system $P$,
a split ordinary dual extension $B\to E\to W$ with the centre identified as in
`DualExtension`, and an equivariant homomorphism $f$ to $X_*(T)$. Its dual
followed by this identification is denoted by $c$. For a twisted Levi the
intended inputs are $T=M_{\rm ab}$, the signed Weyl orbit datum,
$B=\widehat M$, $E=\widehat M\rtimes W$ and $f$ induced by abelianization.
The formula also makes sense when the coefficient homomorphism $c$ has a kernel.

The assertion gives the existence of Weil choices. For each gauge $p$, Weil
choice $H$ and continuous χ-data, put $r=H.\texttt{chiParameter}(p,\chi)$.
With $t=P.\texttt{cocycle}(p)$ the asserted differential equation is

$$r(w)\,{}^{q(w)}r(v)=r(wv)t(q(w),q(v)).$$

The parameter-lift equation in `ParameterCochain` has the factor on the other
side. The two forms agree because $t^2=1$. The statement gives an isomorphism
from $E$ to its `CoveredLGroup` twist by `adjointCocycle f t`, acting as the
identity on $B$ and on $W$. On the underlying space it takes $x$ above $w$ to
$i(c(r(w)))x$ where $i$ denotes the ordinary inclusion. This is the paper's
$m\rtimes w\mapsto m r(w)\boxtimes w$ because $c$ takes values in the centre
of $B$.

A gauge change gives an equivalence with multiplier $c$ applied to the gauge
cochain. After this transition, changing Weil choices gives conjugacy by an
element of $i(c(\widehat T))$. If $\chi'=\chi\zeta$ for continuous ζ-data,
the new map is the old map multiplied on the left by the image of the ordinary
product cochain `H.product`. These comparisons distinguish dependence on χ-data
from conjugacy arising from choices of representatives. The statement assumes
the specified input data and does not assert an ordinary embedding into the
ambient L-group or a correspondence for packets.
