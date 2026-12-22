# Split points of the two-term rigid resolution

`Langlands.Endoscopy.Rigid.Global.Resolution` gives the point sequence of
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.5 pp. 38–40, Lemma 3.5.1 and (3.17).

For a commutative ring $R$, `Points L R` is the discrete group
$\operatorname{Hom}_{\mathbb Z}(L,R^\times)$. Applying this construction
to the [finite presentations](Resolution.md) gives
$$1\longrightarrow P_i(R)\xrightarrow{\mathrm{embed}}
 T_i(R)\xrightarrow{\mathrm{isogeny}} U_i(R),$$
where `TPoints` uses the lattice $Y_i$ of generators and `UPoints` uses
the lattice $X_i$ of relations. These are split coordinates throughout.
The construction for arbitrary $R$ makes no assertion identifying such
coordinates with rational points of a nonsplit torus.

The surjection $Y_i\to M_i$ gives `embed_injective`. Restriction to $X_i$
is trivial on the image. Conversely a homomorphism on $Y_i$ trivial on
$X_i$ factors through $M_i$ by descent along the surjection. This is the
content of `isogeny_eq_one_iff`. There is no assumption that all points of
$U_i$ lift to points of $T_i$.

For $i\le j$, the two transitions `downT` and `downU` are given by
precomposition with the lattice injections. Their squares with the band
transition and the isogenies commute, and they respect identities and
composition. Both transitions are surjective over every $R$. Indeed,
the cokernel of each lattice injection is free. Choose a section of the
quotient map by projectivity, subtract the section composed with the
quotient map from the identity, and identify the resulting image with
the smaller lattice. The resulting left inverse extends any homomorphism
from the smaller lattice to $R^\times$ by precomposition.
