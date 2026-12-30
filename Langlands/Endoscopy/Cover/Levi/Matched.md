# The same ordinary twist on both sides

`LeviMatchedStatement` isolates the change of χ-data in Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), Fact 6.4.4 and Remark 6.4.5 on p. 1284. It uses the
character and parameter calculations of Theorem 3.4.3, Lemma 3.4.4,
Definition 3.4.5 and Lemmas 3.4.7–8 on pp. 1244–1246
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Take the torus $T=M_{\rm ab}$ with signed datum $D$ and the quotient
$a:M\to T$. Write $a_F$ for the continuous map on points and $\pi$ for
the projection from `D.LeviCover a`. In the dual extension $S$ with
centre identification $A$, use the equivariant map $f:\pi_1 M\to X_*(T)$
and its dual $f^*=$ `analyticPull f`. The map $\kappa$ includes the dual
centre in the ordinary Weil form via $A$ and $S$. The statement uses only
these maps and their indicated types, so it also applies to other $a,f$.

Fix a gauge $p$. For each set $k$ of continuous χ-data choose Weil
representatives $H_k$ and put $r_k=H_k.\mathrm{chiParameter}(p,k)$ with
the same reciprocity family throughout. Assume the Weil isomorphisms
$\tau_k$ of `LeviWeilTwistStatement` with underlying value
$\kappa(f^*r_k(w))x$ on $x$ above $w$. Assume `D.IsDoubleCover`,
`D.CharacterFormulas` and the torus correspondence `P.IsCorrespondence`
for the ordinary character map $L$ and family of class bijections $C$.

The conclusion gives the genuine characters $\theta_k$ of the torus
cover attached to $k$ and their inflations $\chi_k$ to the Levi cover.
For every ordered pair $k,l$, the ratio $\zeta=k/l$ is continuous ζ-data
and $z(w)=r_k(w)/r_l(w)$ is an ordinary continuous cocycle for $\widehat T$.
Its character $Lz$ is the character of $\zeta$. Indeed the two cochains
lift parameters for the same twisted multiplication. Twisting the lift
for $l$ by their ratio gives the lift for $k$. Injectivity of the class
bijection identifies $\theta_k$ with the corresponding ordinary twist of
$\theta_l$. The character product law and surjectivity of the projection
then identify $Lz$. If $H_k=H_l$, `D.ParameterFormulas` also gives the
literal product formula $z(w)=H_l.\mathrm{product}(\zeta,w)$.

With $c=f^*z$ and $\delta=Lz\circ a_F$ the claimed formulas are

$$
\tau_k(x)=\tau_l(\kappa(c(w))x),\qquad
\chi_k(y)=\chi_l(y)\,\delta(\pi(y)).
$$

The first uses that $\kappa(c(w))$ lies over $1$ and that both multipliers
come from the abelian dual centre. The second uses the defining equality of
the pullback. Thus the relation in `LeviPacketsStatement` may be taken to
mean that $c,\delta$ arise in this way from a common ordinary cocycle $z$.
The ordinary packet law for this relation and preservation of parameter
tests remain hypotheses of the packet comparison.
