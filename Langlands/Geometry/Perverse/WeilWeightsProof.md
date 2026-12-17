# Preserving the two weight bounds

`Langlands.Geometry.Perverse.weilWeights` proves
[`WeilWeightsStatement`](WeilWeights.md). Fix $\iota$ and write
$U_w(K)$ for the upper bound on $K$. This requires a finite filtration
of each $H^j K$ by punctually pure quotients of weights at most $w+j$.
The two conditions for purity are $U_w(K)$ and $U_{-w}(D_XK)$.

The proof uses the exceptional adjunction provided by
`WeilComplex.isLeftAdjoint_derivedLowerShriek` for each structure map.
Isomorphisms preserve the upper bound and induce isomorphisms in the
opposite direction on duals, so they also preserve `WeilPure`.

The first bound for $D_XK$ at $-w$ is the second for $K$ at $w$. For the
other bound use the biduality isomorphism $K\simeq D_XD_XK$. The upper
bound shifts by $n$ by the ordinary cohomology formula in
`WeilSheaf.ComplexWeights`. To shift the lower bound, the triangulated
opposite category identifies $(K[n])^{\mathrm{op}}$ with
$K^{\mathrm{op}}[-n]$. The shift isomorphism of the duality functor thus
gives $D_X(K[n])\simeq (D_XK)[-n]$. Apply the upper bound formula to this
shift at weight $-w$. The resulting bound is $-w+(-n)=-(w+n)$,
as required for the lower bound on $K[n]$.

For proper $f:X\to Y$, apply the compact direct image estimate from
`DeligneLaumon.Reduction.DirectImage` to $K$ at $w$ and to $D_X K$ at
$-w$. Proper comparison and Verdier exchange give

$$
Rf_!D_X K\simeq Rf_*D_X K\simeq D_Y Rf_! K.
$$

Transport the second estimate along this isomorphism to get purity of
$Rf_!K$, then use proper comparison on $K$ itself to get purity of $Rf_*K$.
