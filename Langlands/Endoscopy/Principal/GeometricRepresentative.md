# The Galois representative and its rational image

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
Appendix E.4–E.5, pp. 199–202, especially the last paragraphs on pp. 201–202
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`),
compare two L-embeddings for the principal datum. This module extracts the
Galois calculation for one related regular pair. All declarations below
are in `Langlands.Endoscopy.Principal`.

## Inputs on points

In `GeometricQuotient`, $G,D$ denote rational points and `Gbar`, `Dbar`,
`Gsc` geometric points over $\overline F$. Here $G$ comes from a quasi-split
connected reductive group with simply connected derived group, $D=G/G_{\rm der}$,
$\theta$ preserves the pinning and $\Gamma$ is the absolute Galois group.
The structure retains the maps and equivariances used on these points,
including compatibility of the two quotient maps under base change and
exactness at $G(\overline F)$. It imposes no surjectivity on rational points.

For $\gamma\in H(F)$ and $\delta\rtimes\theta$ in the twisted coset,
`RelatedTori` uses geometric points of an admissible torus $T$, its
simply connected preimage $T_{\rm sc}$ and the torus $S$ of $\gamma$.
`norm` realizes $T\to T_\theta$ as the quotient by $(1-\theta)T$ on geometric
points. `iso` is the equivariant point isomorphism $S\to T_\theta$ carrying
$\gamma$ to the image of $\delta^*$. The equality `γ_image` locates $\gamma$
in the given torus. `norm_fixed` applies equivariance to that equality and
uses injectivity to show that $\gamma^*$ is fixed.

These are point-level consequences of the geometric hypotheses. Applying
them requires obtaining the related elements, the correct centralizing and
admissible tori and isomorphism, and the following lifts from the principal
datum. The definitions neither characterize regularity and admissibility
nor assert these existence results. They apply equally with archimedean or
nonarchimedean characteristic-zero local fields.

## Representative and proof

Let $g\in G_{\rm sc}(\overline F)$, suppressing its image map to $G$.
The inputs `twisted` and `z_eq` read

$$
\delta^*=g^{-1}\delta\theta(g)\in T(\overline F),\qquad
z_\sigma=g^{-1}\sigma(g)\in T_{\rm sc}(\overline F).
$$

The lift $z$ is locally constant. `z_mul` cancels $\sigma(g)$ after
embedding into $G_{\rm sc}$. In `act_star`, applying $\sigma$ to the first
formula, using rationality of $\delta$ and expanding $z_\sigma$ gives
$\sigma(\delta^*)=\pi(z_\sigma)^{-1}\delta^*\theta(\pi(z_\sigma))$,
where $\pi:T_{\rm sc}\to T$. The proof checks this in $G$ by group
cancellation. Thus in the complex with $T_{\rm sc}$ in degree zero and
$T$ in degree one,

$$
d(z_\sigma^{-1})=\pi(z_\sigma^{-1}\theta(z_\sigma))=
(\delta^*)^{-1}\sigma(\delta^*).
$$

Commutativity of $T_{\rm sc}$ makes $z^{-1}$ a cocycle as well. This
proves `cycle` for `representative` with the signs of E.5.

## Projection and descent

`project` is the map to $[1\to D]$ induced by $q|_T$ in degree one.
It kills the differential because $q$ kills the image of $G_{\rm sc}$.
For any geometric conjugator $x$, `GeometricQuotient.q_twisted` gives the
three factors $q(x)^{-1}q(\delta)q(\theta(x))$. For $x$ coming from
$G_{\rm sc}$, its translate also comes from $G_{\rm sc}$ by `θ_sc`.
The two outer factors are therefore individually one (`q_twisted_sc`).
`projected` identifies the resulting pair as $(1,\operatorname{base}_D(q(\delta)))$.
This already exhibits a rational preimage. `descends` uses fixedness of
base-changed points and injectivity of base change to show Galois invariance
and uniqueness of that preimage. No rationality of $\delta^*$ is required.
