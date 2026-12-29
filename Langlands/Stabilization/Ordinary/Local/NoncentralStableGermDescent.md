# Stable descent and the identity term

`NoncentralStableGermDescent` is the last calculation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.8.6,
pp. 421–422, for the descent formula in III.4.4, p. 363. This is an
auxiliary reduction for the top stable germ in Arthur, *A stable trace
formula III*, §3, pp. 34–35. It works over a nonarchimedean local field
of characteristic zero with the invariant orbital quotients and chosen
measure coordinates.

## The slices

Use $M\subset G$ and $M_\eta\subset G_\eta$ for the two Levi inclusions
`L` and `N`. The compatible slices in `StableGermSlice` identify the centres
of the latter germ calculations with the identity and those of the former
with the corresponding semisimple element. Ellipticity in the Levi is
expressed by equality of the embedded split components there. `W.same`
expresses $A_G=A_{G_\eta}$ for the specified ambient components. No
noncentrality condition is needed for the calculation.

`r` and `c` represent **stable** descent on test quotients at the Levi and
ambient levels. Both satisfy the regular stable row equations. As warned
in III.4.3, p. 362, one cannot infer these equations by commuting ordinary
descent with passage to the stable quotient. Preservation of equisingular
support near the identity is a separate hypothesis on `r`.

## Normalization

`GermCenterChart` embeds the full fixed dual Levi centre into a common
commutative group. Its ambient subgroup is the image of those elements
lying in the fixed dual ambient centre under the specified dual Levi
placement. Write $M^*,G^*,M_\eta^*,G_\eta^*$ for these four subgroups.
In the equal split case the assumptions include the finite index inclusions,
$M^*G_\eta^*=M_\eta^*$, and the ambient inclusion $G^*\le G_\eta^*$.
Thus `W.projection`, the map `centerQuotientMap` written with intersections,
represents
$$
 p:M^*/G^*\longrightarrow M_\eta^*/G_\eta^*.
$$
The result gives surjectivity and identifies the ratio
$[M_\eta^*:M^*]/[G_\eta^*:G^*]$ with $e=|\ker p|^{-1}$.

## The missing term

In `W.rows h q` the `some j` terms are transfers of the smaller maps `h j`.
The `none` term is the proposed descent of the centralizer map `q`, with
the ratio of indices if the split components agree and zero otherwise.
It has weight one. The actual stable germ to be computed is represented by
`stableWeighted` of the ordinary map `g` and the smaller maps `h`.

The hypotheses supply `RawOrbitalExpansion` for `g`, the elliptic family
`E` for these completed rows, agreement of the two split conditions,
`E.Reduction`, and the proper Levi comparisons of its ordinary slices.
In particular the two transfer decompositions use common coefficients,
and the descent, nonstandard comparison and barred centralizer identities
must be given for the completed calculation. The centralizer map `q` must
have stable output on the identity fibre near the origin when the split
components agree. The conclusion holds for any such maps. Identifying `q`
with the unipotent stable germ, identifying the smaller representatives,
constructing the slices and establishing the geometric hypotheses are
separate inputs in the application to III.4.4.

The transpose $r^*$ tends from the stable equisingular filter at the
identity to the corresponding filter at the semisimple class. Every
representative $s$ of the stable germ on the latter filter satisfies,
for sufficiently near stable equisingular $x$ on the centralizer,
$$
 s(r^*x)=
 \begin{cases}
 e\,c^*(q(x)) & A_G=A_{G_\eta},\\
 0 & \text{otherwise}.
 \end{cases}
$$
These values are stable distributions over the prescribed ambient
semisimple fibre. The assertion concerns the inputs $r^*x$. Extending
it to a whole ambient filter needs a generation argument.
