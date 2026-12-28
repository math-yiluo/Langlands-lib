# Compact support modulo a central subgroup

In `Langlands.ZCompact`, `AlmostFG Z` states that $Z$ admits a compact open
normal subgroup $K$ with finitely generated quotient $Z/K$. The normality
witness supplies the quotient group structure. In the intended case $Z$ is
central, hence abelian, so every subgroup is normal. For a discrete finitely
generated group `almostFG_of_discrete` takes $K=1$.

For $Z\leq G$ and a function $f$ on $G$, `BoundedMod Z f` means that a
compact subset of $G/Z$ contains the image of $\{g:f(g)\ne 0\}$.
The function itself need not descend. Let $\rho$ be a representation over a
field $k$, $v$ a smooth vector, $Z$ central and $e$ a $k$-linear endomorphism
commuting with $Z$. For $f(g)=e(\rho(g)v)$, `boundedMod_iff_isCompact` shows
that the condition is equivalent to compactness of the image itself. In fact,
if the coset of $x$ lies outside that image, then $f(x)=0$. For an open
subgroup $U$ fixing $v$, the function vanishes on $xUZ$ by equivariance.
Thus the preimage of the complement is open, so the image is closed in the
quotient. The proof works without a separation hypothesis.

## From compact generation to finite type

`AlmostFG.compact_generators` lifts a finite set of monoid generators of
$Z/K$ and adjoins $K$. The resulting compact set generates $Z$ as a monoid.
For an irreducible $\rho$ and a smooth nonzero $v$, `finite_central_image`
shows that any such compact set acts by finitely many operators. Indeed,
`finite_orbit_image` covers a compact set by finitely many translates of an
open subgroup fixing $v$. And evaluation at $v$ separates central operators,
by applying Schur's lemma to the difference of two of them. The resulting
finite set of operators generates `centralImage ρ Z` as a $k$-algebra, first
by multiplication and then by linear combinations. This proves
`finiteType_of_almostFG`.

## From the support bound to finite generation

For any open subgroup $U$, `finite_cover` covers the compact bound by
finitely many images of $tU$ under the open quotient map. Consequently the
support is contained in a finite union of sets $tUZ$.

Suppose $e$ has range $V^J$ and the $G$-orbit of $v$ spans $V$.
`fg_fixed_of_bounded` uses $U$ fixing $v$. On $tUZ$ one has
$$e(\rho(tuz)v)=\rho(z)e(\rho(t)v).$$
Since $e$ takes the spanning orbit onto a spanning family for $V^J$, the
finitely many $e(\rho(t)v)$ generate `fixed ρ Z hZ J` over the central image.
This uses neither irreducibility nor finite generation of the central group.

For irreducible $\rho$, nonzero $v$ and `AlmostFG Z`,
`finite_fixed_of_bounded` combines these two arguments with `finite_fixed_of_fg`
from `CentralImage`. In particular `finite_of_compact_quotient` takes $e$ to
be the identity and $J=1$ when $G/Z$ is compact, giving finite dimension of
the whole smooth irreducible representation without an averaging hypothesis.

## Source

G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group
in characteristic distinct from p*, arXiv:2010.06462v3,
`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
See §3, Definition 3.1 on p. 6, the dimension assertion of Proposition 3.6
on p. 8, and §3.3 on p. 9, the support definition and cyclic generation
argument immediately before Proposition 3.8. The linear map formulation
isolates the range and central equivariance used of the averaging operator.
The proof needs only a topological group and makes no use of closedness of
$Z$ or local profiniteness.
