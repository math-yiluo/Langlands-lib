# Comparing perverse truncations on the geometric fibre

`Langlands.Geometry.Perverse.geometricTruncation` proves
[GeometricTruncationStatement](GeometricTruncation.md). Let $X$ be separated
of finite type over a finite field $k$, with $\ell$ prime and invertible in
$k$. Write $P$ for pullback of bounded constructible complexes along
$X_{\bar k}\to X$, and $t$ and $s$ for the [middle t-structures](TStructureProof.md)
on $X$ and $X_{\bar k}$ respectively.

The proof uses only the forward directions of the two equivalences in
[geometricBounds](GeometricBoundsProof.md). They say that $P$ preserves
the upper and lower bounds in every degree. Together with `pullCommShift`
and `pullTriangulated`, they let us apply the following general argument
for a triangulated functor preserving both bounds.

## The arrows to and from the pullback

For `compareTruncLE`, take the truncation triangle
$$
 A=t^{\le n}K \xrightarrow{i} K \longrightarrow B=t^{\ge n+1}K
 \longrightarrow A[1].
$$
Write $L=s^{\le n}$ and let $\iota$ denote its counit. Since $PA$ lies in
degrees $\le n$, the map $\iota_{PA}$ is invertible. Since $PB$ lies in
degrees $\ge n+1$ and $P$ takes the triangle to a distinguished triangle,
`isIso₁_truncLE_map_of_isGE` makes $L(Pi)$ invertible as well. Both maps
are natural in $K$, so their componentwise invertibility gives the natural
isomorphism
$$
 e_K\colon PA \xrightarrow{\iota_{PA}^{-1}} L(PA)
 \xrightarrow{L(Pi)} L(PK).
$$
Naturality of $\iota$ gives $\iota_{PK}\circ e_K=Pi$.

For `compareTruncGE`, take the cut between $n-1$ and $n$, with
$A=t^{\le n-1}K$ and second arrow $p\colon K\to B=t^{\ge n}K$.
Write $G=s^{\ge n}$ with unit $\eta$. The bound on $PB$ makes
$\eta_{PB}$ invertible. The bound on $PA$ makes $G(Pp)$ invertible by
`isIso₂_truncGE_map_of_isLE`. The resulting natural isomorphism is
$$
 f_K\colon PB \xrightarrow{\eta_{PB}} G(PB)
 \xrightarrow{G(Pp)^{-1}} G(PK).
$$
Naturality of $\eta$ gives $f_K\circ Pp=\eta_{PK}$.

## Perverse cohomology

After inclusion of the heart, `perverseCohomology` is by definition the
shift by $n$ followed by `truncLE 0` and then `truncGE 0`.
`compareShiftTrunc` applies the lower comparison first, then the upper
comparison inside $s^{\ge 0}$, and finally the shift isomorphism of $P$.
This gives the natural comparison of the underlying complexes in the
geometric derived category
$$
 P(t^{\ge 0}t^{\le 0}(K[n]))
 \simeq s^{\ge 0}P(t^{\le 0}(K[n]))
 \simeq s^{\ge 0}s^{\le 0}P(K[n])
 \simeq s^{\ge 0}s^{\le 0}((PK)[n]).
$$
