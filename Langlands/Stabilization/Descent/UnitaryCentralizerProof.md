# The twisted centralizer at the unitary identity

`Langlands.Stabilization.Descent.unitaryCentralizer` proves
[`UnitaryCentralizerStatement`](UnitaryCentralizer.md) for every supplied
[`UnitaryOrbit.Chart`](UnitaryChart.md). Write $K=\overline{\mathbb Q}$,
$P=\operatorname{diag}(1,1,1,-1)$ and $Z$ for the full twisted centralizer
at the rational identity. In the chart's row convention, `geomFull_image`
gives
\[
  \rho(Z(K))=\{X\in\mathrm{SL}_4(K)\mid XPX^t=P\}.
\]
Indeed `full` gives the fixed equation, `det` gives the determinant and
`onto` lifts every determinant-one matrix. The chart also makes $\rho$
injective.

## From the matrix locus to connectedness

`OrthogonalImage` works over $K$ with a nonsingular symmetric matrix $B$.
The class of $B/2$ for the scalar involution has polar matrix $B$.
Let $U$ be its norm-one isometry group scheme. The proof constructs a
morphism $U\to\mathrm{SL}_4$ using `OrthogonalMatrix.scalarMatrixPoint`.
On every affine test algebra the norm-one condition gives determinant one
by `mem_range_scalarNormOne_affine_iff`. The matrix map commutes with
change of test algebra, so `AffinePointComparison.map` recovers the
morphism. `coord_incl` compares its $K$-points with evaluation of the
regular matrix entries used by the chart. The image is exactly the locus
$XBX^t=B$ in $\mathrm{SL}_4(K)$. For the reverse inclusion, first lift
$X$ to the isometry group by `exists_scalarMatrixPoint_eq`, then use its
determinant to lift to $U$.

Suppose a smooth affine closed subgroup $H\subseteq\mathrm{SL}_4$ has
this same image on $K$-points. By `AffineCartierSmoothProof.isReduced`,
$U$ is reduced. The inclusion on $K$-points therefore factors the
morphism through $H$ by `SubgroupFunctor.factorOfAlgClosedPoints`.
Now `CliffordSpin.connectedSpace_scalarNormOne` gives connectedness of
$U$ for the nondegenerate form. Hence the factorization lands in $H^\circ$.
Every $K$-point of $H$ lifts to $U$ by the opposite inclusion of images
and cancellation of the closed immersion. Thus every such point lies in
$H^\circ$. The Jacobson criterion
`IdentityComponent.connectedSpace_of_forall_mem_range` proves $H$ connected.

`connected_full` applies this argument to $Z_K$ using $B=P$ and the
specified splitting `C.e`. The comparison `geometric_mem` uses naturality
of `baseChangeCoeffEquiv` to match the base-changed inclusion with the
map on geometric points. Connectedness descends along
$\operatorname{Spec} K\to\operatorname{Spec}\mathbb Q$.

## Rational points and noncommutativity

For $X=\rho(t)$ in the fixed locus, applying $\sigma$ entrywise to the
fixed equation gives $(\sigma X)P(\sigma X)^t=P$. In the outer branch
of the chart, $\rho(\sigma\cdot t)P(\sigma X)^t=P$ as well. Cancelling
the two invertible right factors gives $\rho(\sigma\cdot t)=\sigma X$.
The other branch gives the same equality directly. Consequently each
entry of a rational centralizer point belongs to $\mathbb Q$ by the
fixed-field theorem `InfiniteGalois.mem_range_algebraMap_iff_fixed`.
Conversely, lift a special orthogonal matrix with rational entries to
$t$. Injectivity of $\rho$ makes $t$ Galois fixed. The affine descent
lemma `StableIndexCount.exists_geometricPoint` gives a rational lift,
and `geometricPoint_mem_geomFull_iff` puts it in the rational centralizer.
This proves `rational_image`.

For `noncommuting` take $d=\operatorname{diag}(1,-1,1,-1)$ and
$w=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\oplus I_2$.
Both have determinant one and preserve $P$. Their lifts cannot commute
since the entry in the first row and second column of $dw$ is $1$ and
that of $wd$ is $-1$.

## The pinned coordinates

For any $x$ with $m(x)=g(a)$, put $q=q(x)$. By
[`m_q_of_m_eq_g` and `unitaryTransport`](UnitaryTransportProof.md),
$m(q)J=dJ=S$. Write $T=m(t)$ and $\theta_J$ for the pinned twist.
The full centralizer condition `MW.Neutral.full_iff` reads
$q\theta_J(t)=tq$. Multiplying the matrices of the two sides on the
right by $JT^t$ gives respectively $S$ and $TST^t$, since
$m(\theta_J(t))JT^t=J$. The converse follows by cancellation and
injectivity of $m$. Also $\det T=1$. The isomorphism
`C.D.groupIso.symm ≪≫ C.e` realizes these coordinates on the geometric
group. Applying the connectedness argument with $B=S$ now identifies
`connectedPoints` itself with the special orthogonal condition on $T$.

## Stable and neutral images and the counts

For a connected group the identity map factors through the identity
component. Thus `neutral_range` identifies the two images on every test
scheme. Applied to $Z$, this gives equality of the neutral and full
geometric images. The stable image lies between them by
`neutral_le_stable` and `geomStable_le_geomFull`. On rational points,
`schemeCentralizer` identifies the full image and the same factorization
identifies the neutral one. The geometric membership criteria for the
stable and full groups give the remaining rational equality. All three
rational subgroup indices are therefore the index of the top subgroup,
which is one.

Any two fixed geometric cosets in the centralizer have representatives
$u,v\in Z(K)$, so $vu^{-1}$ belongs to the stable image by the geometric
equality. The cosets coincide, and the identity represents one. This
proves $\widetilde\iota=1$. The formula
$\widetilde\iota=\iota j$ from `stableIndexCount` forces both natural
numbers $\iota$ and $j$ to be one. This calculation concerns the
centralizer at the chosen identity. It requires neither a special
prenorm nor a count of the rational classes of the whole stable orbit.
