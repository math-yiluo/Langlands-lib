# Localization of the global rigid band

`Langlands.Endoscopy.Rigid.Global.bandLocalization` implements the map
$\operatorname{loc}_v^P$ on points over $\overline{F_v}$ in T. Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.3 pp. 30–31 (3.11) and the adjoining finite-level definitions.

Fix the family `ι` of embeddings of closures and a place $v$ of the
number field $F$. For each global index $i$, the inverse image of its
open normal subgroup under `decomp ι v` gives the local level `i.atPlace ι v`
with the same order. `levelLocalization` maps a point $x$ at this local
level to a [point of the global finite band](Band.md) by

$$
   \varphi\longmapsto\langle\operatorname{loc}_v^M\varphi,x\rangle.
$$

Here the [character restriction](Characters.md) evaluates the $v$ coordinate
on the local quotient inside the global Galois quotient. The
[local pairing](LocalPairing.md) is multiplicative in $x$ and carries
addition of characters to multiplication of values. This constructs a
homomorphism. Compatibility with transitions follows by first commuting
restriction with inflation and then evaluating the inflated local character.

`bandLocalization` takes the compatible family of these maps applied to
the projections of $u_v(\overline{F_v})$. Each coordinate factors through
a discrete local level, proving continuity into the inverse limit.
`proj_bandLocalization_outside` gives the identity point at level $i$ if
$v$ lies outside its finite set of places. For $\sigma\in\Gamma_v$,
`bandLocalization_smul_eval` gives the equivariance formula

$$
 (\operatorname{loc}_v^P(\sigma x))_i(\varphi)
   =\sigma\big((\operatorname{loc}_v^P(x))_i(
     \operatorname{decomp}_v(\sigma)^{-1}\varphi)\big).
$$

It follows from the local evaluation formula and equivariance of character
restriction. This construction concerns the bands. Localization of gerbes
also requires compatibility of their extension classes.
