# The adelic comparison in degree two

`Langlands.Endoscopy.Rigid.Global.AdelicComplex` defines the target and
coefficient maps for the adelic condition in T. Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.5 pp. 39–40, from (3.17) to Proposition 3.5.2.

## The inverse limit complex

Fix a [tower](Band.md) $S$ and write $T_n,U_n$ for the [discrete
adelic modules](AdelicResolution.md) at stage $n$. Denote their isogeny
on points by $f_n$. A continuous cochain with values in the inverse limit
is given by a family of continuous cochains compatible under all transition
maps. This uses the subspace topology from the product of the discrete
groups. All the formulas below are imposed at every $n$, with the index
suppressed.

The total differential in multiplicative notation is
$$D(a,b)=(\partial a,f(a)(\partial b)^{-1}).$$
A `Cocycle` consists of compatible continuous cochains $a$ of degree two
in $T$ and $b$ of degree one in $U$, satisfying
$\partial a=1$ and $f(a)=\partial b$. For two cocycles $(a,b),(a',b')$,
a `Change` consists of a continuous one-cochain $t$ in $T$ and a zero-cochain
$u$ in $U$ satisfying
$$
\begin{aligned}
a(\sigma,\tau)t(\sigma\tau)&=t(\sigma)\sigma(t(\tau))a'(\sigma,\tau),\\
b(\sigma)\sigma(u)&=f(t(\sigma))u b'(\sigma).
\end{aligned}
$$
These equations say that the ratio is $D(t,u)$. Both $t$ and $u$ must
be compatible across the tower. Allowing unrelated witnesses at each
level would only compare the images in the limit of cohomology groups.

Pointwise identity, inversion, and multiplication give reflexivity,
symmetry, and transitivity by commutativity and equivariance of the maps.
`H2` is the quotient by existence of a `Change`. `Cocycle.toClass_eq_iff`
recovers this criterion from equality in the quotient.

## The coefficient maps

For an `AdelicBandCocycle`, `ofBand` projects to each stage, applies the
[band inclusion](ResolutionPoints.md) to form $a$, and takes $b=1$.
Equivariance preserves the cocycle identity. The image lies in the kernel
of the isogeny, so $f(a)=1$. A continuous band coboundary gives a `Change`
by applying the same inclusions to its one-cochain and taking $u=1$.
This proves `ofBand_congr`.

For a [global band class](Gerbe.md), `BandH2.adelicImage` first applies
[adelizeBand](AdelicBand.md) to a representative, then uses `ofBand` and
passes to the quotient. Equivariance and `ofBand_congr` prove independence
of the representative. The comparison with a specified adelic cocycle $x$
can therefore be expressed as equality with the class of `ofBand S x`.
The construction of the distinguished $x$ and the existence and uniqueness
in Proposition 3.5.2 are separate from the definition of this map.
