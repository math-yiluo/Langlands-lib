# Localization of the adelic torus pairing

`Langlands.Endoscopy.TransferFactor.Global.TorusLocalizationStatement` is
the compatibility input in Langlands and Shelstad, *On the definition of
transfer factors* (`langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`),
§6.3, (6.3.1), used again in the proof for $\Delta_I$ in §6.4. See also
Kottwitz, *Stable trace formula: elliptic singular terms*
(`kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`),
§2.3, Lemma 2.4 and Corollary 2.5, pp. 376–377, specialized to tori.

Let $T/F$ be a torus over a number field, $K=\bar F$ and
$B=K\otimes_F\mathbb A_F$. Fix embeddings $i_v:K\hookrightarrow\overline{F_v}$
over $F$. The condition `IsAssembled` on $y$ and $(x_v)$ uses one locally
constant Galois 1-cocycle $z$ with values in $T(B)$. Its projection to
$T(B)/T(K)$ represents $y$. Restricting $z$ to the local Galois group via
$i_v$ and evaluating the coefficients by
$k\otimes a\mapsto i_v(k)a_v$ gives a representative of $x_v$.
`geometricComponent` includes the identification of points after base
change to $F_v$.

For $\kappa\in\widehat T^{\Gamma_F}$, `IsDualImage` compares the character
of the geometric cocharacter lattice with the local character after
extension through $i_v$ and the canonical tower isomorphism. `PairsAt`
uses this local image $\kappa_v$. At finite places `HasPlaceValue` is
`Langlands.Endoscopy.LocalDuality.HasTorusValue` from `LocalDuality.TorusCup`.
At infinity `HasInfiniteTorusValue` writes out the Tate representative.
For a norm-zero cocharacter $m$, a real place has cocycle taking the
value $m(-1)$ at conjugation and $1$ at the identity. This follows from
using the normalized fundamental cocycle with value $-1$ at the pair of
conjugations in the degree minus one cup formula. At a complex place the
norm condition forces $m=0$. In both cases the value is $\kappa_v(m)$.

The statement says that if $d_v=\langle x_v,\kappa_v\rangle$, then
$d_v=1$ outside a finite set and
$$\left\langle y,\kappa\right\rangle=\prod_v d_v.$$
The global pairing is `HasAdelicTorusValue` from
`Langlands.Stabilization.Elliptic.AdelicTorusDuality`, with the arithmetic
fundamental classes. This is a named duality premise for the product
formulas. It does not assume that $z$ is diagonal or that $y$ is trivial.
