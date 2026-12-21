# The symmetric coroot orbit of the elliptic datum for SL₂

`Langlands.Endoscopy.Cover.EndoscopicSL2.OrbitStatement` specializes the
construction of T. Kaletha, *Covers of reductive groups and functoriality*,
§3.1, (3.1.1)–(3.1.3) and Remark 3.1.5, pp. 45–47
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The orbit pullback is that of T. Kaletha, *On L-embeddings and double covers
of tori over local fields*, §3.1, pp. 1236–1237, Definition 3.1.1
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

## The matrix computation

Let $F$ be a field of characteristic zero, $E=F(\sqrt d)$ a quadratic
field and $\tau:E\hookrightarrow K$ an embedding into a separably closed
separable closure of $F$. Use a topological group $W$ with a continuous
dense projection $q$ into $\mathrm{Gal}(K/F)$. This includes the Galois
form by taking the identity. The datum is `quadraticDatum` from
[SL2QuadraticDatum](../Data/SL2QuadraticDatum.md). Its subgroup $W_E$
stabilizes $\tau$. Write $H$ for the actual norm kernel `schemeTorus d`.
The statement includes maximality of its matrix embedding, the image of
its dual in the datum, and the identification of the endoscopic element
with the image of `LocalDuality.quadraticKappa`.

In the basis $(e,h,2f)$ of [SL2EllipticTorus](../Data/SL2EllipticTorus.md),
the reflection word $n(c)$ is the product of upper, lower and upper
root elements with parameters $c,-1/(2c),c$. The scale of the lower
coordinate comes from $2f$. The statement asks that `weylHom` be this
pinned representative off $W_E$ for some scale and that its Tits cocycle
be identically one. The adjoint torus of $\widehat H$ is trivial, so there
is no additional pinning correction in (3.1.3).

For each scale $a$ the single positive coroot `corootWord a` is
$c\mapsto n(ac)n(a)^{-1}$. In the coordinate on $\widehat H$ obtained by
evaluation at the cocharacter with $\tau$-coordinate one, the statement
asks that the exponent of this map be uniquely $2$. Every lift in the
endoscopic subgroup acts on this word by the identity over $W_E$ and by
inversion on the other coset. Thus the two opposite coroots give one
symmetric orbit with fields $E$ and $F$.

## The group of points

For exponent $m$, `orbitPullback d m` consists of pairs of a rational point
$h$ of $H$ and a class $[x]\in E^\times/N_{E/F}E^\times$ such that
$x/\bar x=z^m$, where $z$ is the coordinate `rationalTorusEquiv d h`.
For one symmetric orbit the multiplication map on kernel factors is the
identity. The last conclusion gives an isomorphism for the coroot exponent
with [rootCover](../EllipticSL2/RootCover.md), carrying $(h,[x])$ to
$(z,[x])$. Over a local field with `LocalClasses d` the norm quotient
in the kernel is the sign group via `rootSplit`. The statement concerns
underlying groups, so it also makes sense without the local index-two
property. It does not address topology on the cover or the transfer factor.
