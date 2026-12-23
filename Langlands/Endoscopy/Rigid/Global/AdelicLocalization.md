# From adelic equality to localizing homomorphisms

`AdelicShapiro.localizingMap` constructs the homomorphism underlying
Kaletha, *Global rigid inner forms*, §3.6, diagram (3.20), under the
adelic equality from §3.5. In the geometric coordinates used here the
extension of scalars on the band is an isomorphism `extendBand`. This
lets us express the map directly as a continuous homomorphism from the
local extension $W$ to the global extension $E$ covering the chosen
embedding of Galois groups $j_v$. Its map on kernels is
`geometricLocalization`.

Fix a tower $S$, normalized continuous local factor sets $c_w$ at all
places, and a global class $\xi$. Assume that $E$ represents $\xi$ and
that $W$ has a continuous section $s$ with factor set $c_v$ (the predicate
`AdelicShapiro.Represents`). The remaining hypothesis is

$$
  \operatorname{adelicImage}_S(\xi)=\operatorname{adelicClass}_S(c).
$$

For a representative $d$ supplied by a section $t$ of $E$, this equality
provides a change from the induced cocycle to the principal image of $d$
in the complex of adelic tori. `restrictBand_cocycle` identifies the
restriction of the first cocycle with $\ell_v(c_v)$, where $\ell_v$ is
geometric localization. Indeed, evaluation on each finite character at
$(v,1)$ gives the original local value by the Shapiro restriction formula.
Restriction of a principal point gives the original global point. Thus
`exists_cochain` obtains a continuous $b$ from `Change.cochain` satisfying

$$
 \ell_v(c_v(\sigma,\tau)) b(\sigma\tau)
 = b(\sigma)\,{}^{j_v(\sigma)} b(\tau)\,d(j_v(\sigma),j_v(\tau)).
$$

These data give a `LocalComparison`. Its homomorphism sends $s(\sigma)$
to the product of the inclusion of $b(\sigma)$ and $t(j_v(\sigma))$.
The construction uses the adelic equality as input and makes no claim
here about existence or uniqueness of a canonical global class.
