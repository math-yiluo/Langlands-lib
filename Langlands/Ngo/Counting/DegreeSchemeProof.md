# One Frobenius for all extension degrees

The theorem `degreeScheme` proves [`DegreeSchemeStatement`](DegreeScheme.md)
using the geometric twist presentation of Ngô,
*Le lemme fondamental pour les algèbres de Lie*,
§§8.1.3–6, pp. 136–138. It treats the separated finite-type scheme case of
the formula over varying finite extensions on p. 140, with trivial lattice.

## The mass in degree $n$

Write $P=G(\bar k)$, $M=X(\bar k)$ and let $c:P\to B$ be the component
projection. Write $\sigma,\tau,\varphi$ for geometric Frobenius on $P,M,B$
respectively. By [pointComponents](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md),
$B$ is finite, $c$ is onto and $c\sigma=\varphi c$. Choose a section $t$
of $c$. Induction gives $c\sigma^n=\varphi^n c$, and `degreeAction` gives
compatibility with the action on $M$.

Fix $n>0$. [`degreeNeutral`](DegreeNeutralProof.md) gives surjectivity of
$h\mapsto h(\sigma^n h)^{-1}$ on $\ker c$ and finiteness of
$U_n=(\ker c)^{\sigma^n}$. [`degreeGeometric`](DegreeGeometricProof.md) gives
finiteness of each $M_{b,n}=\{x\in M:t(b)\cdot\tau^n x=x\}$.
Thus [componentAverage](ComponentAverage.md) applies to the two powers.
It gives finitely many isomorphism classes and finite automorphism groups
in `DegreeTwists` for each positive degree, independently of the character.

Surjectivity of $c$ turns $\kappa(c(\sigma p))=\kappa(c(p))$ into
$\kappa\varphi=\kappa$, hence $\kappa\varphi^n=\kappa$ by induction.
The weighted identity in `componentAverage` now reads
$$
 |U_n|\sum_{[(x,p)]}\frac{\kappa(c(p))}{|\mathrm{Aut}(x,p)|}
 =\frac{1}{|B|}\sum_{b\in B}\kappa(b)|M_{b,n}|.
$$
The left side is exactly `degreeMass`, which uses the fixed kernel order
directly.

## The restriction over the base field

Put $V_i=H_c^i(X_{\bar k},\overline{\mathbf Q}_\ell)$ and write $F_i$ for
`compactFrobenius` on $V_i$. [`compactTranslationAction`](CompactTranslationProof.md)
gives bijectivity of $F_i$ and a representation $\rho_i$ of $B$ with
$\rho_i(c(p))=T_p^*$, the pullback by translation. Its covariance identity
and surjectivity of $c$ give $F_i\rho_i(b)=\rho_i(\varphi b)F_i$ for every
$b$. Surjectivity also identifies the intersection defining
`compactCharacterSpace` over all $p\in P$ with the simultaneous
$\kappa$-eigenspace of $\rho_i$ over all $b\in B$.

`gradedPowerProjection` substitutes this equality of subspaces and uses
`FiniteCharacter.restrict` to obtain automorphisms $R_i$ of the actual
character spaces. Both $F_i$ and its inverse preserve these spaces by
covariance and invariance of $\kappa$. The inclusion carries $R_i$ to the
action of $F_i$, giving `IsCharacterFrobenius` before any exponent is chosen.

By [geometricCompact](GeometricCompactProof.md), all $V_i$ are finite
dimensional and vanish outside a finite set $s$ of integers. The same
vanishing holds for the subspaces. `alternatingTraceOn` reduces both
`finsum` expressions to sums over $s$, using zero trace on the zero space
and $(-1)^i=(-1)^{|i|}$. On this finite family,
[alternatingTraceSum_restrict](../../Representation/Finite/CharacterTraceSumProof.md)
gives, for every $n$,
$$
 \frac{1}{|B|}\sum_{b\in B}\kappa(b)\sum_i(-1)^i
 \operatorname{Tr}(\rho_i(b^{-1})F_i^n)
 =\sum_i(-1)^i\operatorname{Tr}(R_i^n).
$$
Here the [projector calculation](../../Representation/Finite/CharacterTraceProof.md)
uses `restrict_pow_apply` to identify the power of the restriction with
the ambient power on included vectors.

For $n>0$, `degreeGeometric` at $t(b)$ identifies $|M_{b,n}|$ with the
inner sum on the left. Indeed $c(t(b)^{-1})=b^{-1}$, so the inverse
translation contributes $\rho_i(b^{-1})$ once, while Frobenius contributes
$F_i^n$. Substituting into the mass identity gives `degreeCharacterTrace`
for the same family $R$ in every positive degree.
