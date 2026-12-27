# Geometric pairing on opposite root lines

`RootLinePairingStatement` compares the bracket defining the canonical
quadratic form in AGIKMS, Appendix D.3, p. 185, with the invariant form
used in the proof of Lemma D.3.1, p. 187. The vectors here may have
arbitrary nonzero normalizations.

Let $G$ be an affine connected reductive group locally of finite type over
a characteristic-zero field $K$, with split maximal torus $T$ and a root
datum for its inclusion. Suppose the bilinear form $\beta$ on the Lie
algebra satisfies $\beta([z,x],y)=\beta(z,[x,y])$. Two weight spaces pair
to zero unless their weights are opposite.

For a root $\alpha$ let $H$ be the tangent vector of its coroot. If
$x\in\mathfrak g_\alpha$ and $y\in\mathfrak g_{-\alpha}$ are both
nonzero, then $H\ne0$ and there is a unit $c\in K^\times$ with
$$
[x,y]=cH,\qquad \beta(x,y)=c\,\beta(H,H)/2.
$$
The coefficient $c$ is the value of the canonical opposite-pair form on
$x+y$ by its defining bracket equation. The conclusion about $\beta$
also applies when the bilinear form is degenerate.
