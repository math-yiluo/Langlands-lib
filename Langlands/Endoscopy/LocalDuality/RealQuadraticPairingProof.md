# Proof of the real norm-one pairing formulas

`Langlands.Endoscopy.LocalDuality.realQuadraticPairing` proves
[`RealQuadraticPairingStatement`](RealQuadraticPairing.md). The statement
specializes the pairing of T. Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Examples 3.4 and 3.14, Remark 3.27, (3.5.1) and
Example 3.37 (`singapore-endoscopy-beyond-2024`, pp. 61, 65, 69–70 and 74) to
the norm-one torus of a quadratic extension of $\mathbf R$. The proof below is
a direct computation from the norm sequence. It does not follow the cup
product route of the source.

Let $E/\mathbf R$ be quadratic, $T$ its norm-one torus, and $\sigma$ complex
conjugation. Fix an embedding $\tau:E\hookrightarrow\mathbf C$. For a point
$w\in T(\mathbf C)$ let $u(w)\in\mathbf C^\times$ be its $\tau$-coordinate
(`normOneCoordinate`). The lemmas used below are in
[`RealBoundary`](RealBoundary.md) and [`NormBoundaryProof`](NormBoundaryProof.md).

## The norm character

`realSignHom` is the homomorphism $\mathbf R^\times\to\mathbf C^\times$ taking
$t$ to $1$ for $t>0$ and $-1$ for $t<0$. By `real_norm_mem` the norm group of
$E$ is $\mathbf R_{>0}$. Thus `real_normSign` shows that `normSign E t` is the
sign of $t$. Consequently `real_isNormCharacter_iff` says that a character
$\chi$ is a norm character exactly when $\chi(c)=\operatorname{sign}(t)$
whenever $c=\partial t$ in the sense of `IsNormBoundary`.

`normBoundary` gives an isomorphism
$e:\mathbf R^\times/N(E^\times)\to H^1(\mathbf R,T)$ whose graph is
`IsNormBoundary`. Hence every class is a boundary
(`real_exists_normBoundary`). The sign is trivial on $N(E^\times)$, so it
descends to the quotient. The composite of this quotient character with
$e^{-1}$ is a norm character. Any two norm characters agree on every class
because every class is a boundary, so the character is unique. The proof
obtains the embedding needed for `real_norm_mem` from `IsAlgClosed.lift`.

## The cocharacter formula

Suppose $\chi$ is a norm character, $c=\partial t$ and $v\in\mathbf C^\times$.
By `hasRealNormValue_iff_sign`, `HasRealNormValue E s c v` holds exactly when
$v=\operatorname{sign}(t)$, and $\chi(c)=\operatorname{sign}(t)$. Conversely,
if the graph of $\chi$ is `HasRealNormValue` at $s$, take $v=\chi(c)$. The same
lemma then gives $\chi(c)=\operatorname{sign}(t)$ for every boundary
$c=\partial t$.

## The cocycle formula

**Conjugation on a coordinate** (`real_coordinate_conj`). The kernel inclusion
into $(E\otimes_{\mathbf R}\mathbf C)^\times$ commutes with the Galois action.
By `splitWeilPoint_smul`, the $\tau$-coordinate of $\sigma w$ is $\sigma$
applied to the coordinate of $w$ at the other embedding
$\sigma^{-1}\circ\tau\neq\tau$ (`real_conj_embedding_ne`). Since $w$ has norm
one, `splitWeilPoint_norm` shows that this other coordinate is $u(w)^{-1}$.
Hence $u(\sigma w)=\overline{u(w)}^{\,-1}$.

**Reality** (`real_coordinate_exists`). Let $z$ be any cocycle. Since
$\sigma^2=1$ and $z(1)=1$, the cocycle identity gives
$1=z(\sigma)\,\sigma(z(\sigma))$. Applying $u$ and the previous step gives
$1=u\,\bar u^{-1}$ with $u=u(z(\sigma))$. Hence $\bar u=u$, so $u$ is a
nonzero real number $r$.

**Comparison of coordinates** (`embeddingEvaluation_normOneCoordinate`). The
statement reads this coordinate through `embeddingEvaluation` after
`TensorProduct.comm`. Both conventions send $a\otimes b$ to $\tau(a)\,b$.
Tensor induction (`tensorEmbeddingEquiv_eq_embeddingEvaluation`) shows they
agree, so the statement's coordinate is $u(z(\sigma))$.

**The equivalence.** Let $\chi$ be a norm character and let $z$ be a locally
constant cocycle representing $c$. Its coordinate at $\sigma$ is a real unit
$r$, and `real_boundary_of_coordinate` gives $c=\partial r$. Hence
$\chi(c)=\operatorname{sign}(r)$. Conversely, suppose the cocycle formula holds
and $c=\partial t$. The definition of `IsNormBoundary` supplies a locally
constant representative $z$ of $c$. Let $r$ be the real unit given by the
formula, so $\chi(c)=\operatorname{sign}(r)$. As before $c=\partial r$, and
`real_normBoundary_iff` shows that $r$ and $t$ have the same sign. Hence
$\chi(c)=\operatorname{sign}(t)$.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
