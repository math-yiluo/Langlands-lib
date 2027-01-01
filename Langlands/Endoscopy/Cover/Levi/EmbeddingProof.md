# The covered Levi embedding and change of gauge

`Langlands.Endoscopy.Cover.leviEmbedding` proves
[`LeviEmbeddingStatement`](Embedding.md). It establishes the extension
argument for the first formula in the proof of Kaletha, *On L-embeddings
and double covers of tori over local fields*, Lemma 6.4.3(1), pp. 1283–1284.
The pinned action and factor identities of `IsLeviSection` are inputs.
The proof works over the given topological group $W$ and does not construct
a pinning.

## Coordinates and extension

Write $i_t$ for `inl A t`, $s_t$ for `lift A t`, and $p_t$ for
`projection A t`. The splitting $s$ of the ordinary extension gives a
kernel coordinate $d(x)$ in $D$ by
$$
 S.\mathrm{inl}(d(x))=x.\mathrm{val}\,s(p_t(x))^{-1}.
$$
The right side has trivial projection. Exactness places it in the image of
$S.\mathrm{inl}$, so `CoveredLGroup.dualCoord` can use the inverse on
this image. The displayed equality proves continuity of $d$ because
$S.\mathrm{inl}$ is a closed embedding. Normalization of the cocycle
makes the underlying value of $i_t(d)s_t(w)$ equal to
$S.\mathrm{inl}(d)s(w)$. Thus its coordinates are $(d,w)$, and every
$x$ equals $i_t(d(x))s_t(p_t(x))$.

Put $J=T.\mathrm{inl}\circ j$ and $z_t(w,v)=A.\mathrm{center}(\mathrm{factor}\ q\ t\ w\ v)$.
In `IsLeviSection.existsUnique_embedding` the continuous map is
$$
 \eta(i_t(d)s_t(w))=J(d)n(w).
$$
For $k\in D$ let $k'$ be its conjugate under $s(w)$ in the ordinary
extension. By normalization, `lift_mul_inl_of` gives
$s_t(w)i_t(k)=i_t(k')s_t(w)$. Applying the lift product formula of
[`CoveredLGroup.law`](../CoveredLGroupProof.md) gives
$$
 (i_t(d)s_t(w))(i_t(k)s_t(v))=i_t(dk'z_t(w,v))s_t(wv).
$$
The section identities give the very same product after applying $J$ to
the kernel factors and replacing the lifts by $n$. This proves
multiplicativity. The factor identity at $(1,1)$ yields $n(1)=1$, so
$\eta$ restricts to $J$. Its projection is $p_t$ because $n$ is a section.
Equality of images therefore forces equal $W$-coordinates. Cancelling
$n(w)$ and using injectivity of $J$ gives equal kernel coordinates.
Uniqueness follows from the formula on all coordinate pairs.

## Transport

For the central case of Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, §2.6, (2.6.3), pp. 32–33, the source
cocycle is $t$ and the target is $u$. From `IsTransition` the theorem
`CoveredLGroup.law` supplies the equivalence $e$ fixing the kernel and
multiplying on the left by the cochain in the underlying extension. In
particular, with $C(w)=A.\mathrm{center}(c(w))$,
$$
 e(s_t(w))=i_u(C(w))s_u(w).
$$

`IsLeviEmbedding.transport` takes $a=T.\mathrm{inl}(g)$ and forms the
homomorphism $f(y)=a\eta(e^{-1}(y))a^{-1}$. On the kernel this equals
$J'=T.\mathrm{inl}\circ j'$ by the hypothesis on $j'$. Evaluating on the
last display gives
$$
 J'(C(w))f(s_u(w))=a n(w)a^{-1}=J'(C(w))n'(w).
$$
Left cancellation identifies $f(s_u(w))$ with $n'(w)$. Conjugation
preserves injectivity of $j$, and projecting the section comparison gives
$T.\mathrm{rightHom}(n'(w))=w$. Applying $f$ to the action and lift product
relations in the twist by $u$ gives the other two identities of
`IsLeviSection`. Every embedding for the new data agrees with $f$ on all
products $i_u(d)s_u(w)$. Evaluating at $e(x)$ and using uniqueness for the
original data proves $\eta'(e(x))=a\eta(x)a^{-1}$ for every pair of
embeddings in the statement.
