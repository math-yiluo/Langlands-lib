# A presentation of Picard components by degrees

For a finite group $\Gamma$ acting on an abelian group $N$ through $\rho$,
`DegreeRelations X ρ r` records coordinates for $W=J^\Gamma$, an additive
identification $d$ of Picard components of $J$ with $N$, and the effect
of $r:W\to J$ on the individual factors. On the $g$-factor the required
formula is $n\mapsto\rho(g)n-n$ in degree coordinates. `ofAction`
proves this formula when the restrictions are differences of endomorphisms
with the identity and the endomorphisms act on degrees by $\rho$.

Write $C(G)$ for `picardComponents X G` and take smooth affine commutative
group schemes. Given $q:J\to K$ with $C(W)\to C(J)\to C(K)\to 0$ right
exact, `DegreeRelations.equiv` gives $C(K)\simeq N_\Gamma$. Indeed,
$C(q)d^{-1}$ is invariant since each difference is in the image of
$C(r)$. This gives `fromCoinvariants`, which is surjective by surjectivity
of $C(q)$. Conversely, the degree modulo the action vanishes on the whole
image of $C(r)$ by decomposing a class of $W$ into the sum of its
coordinates. This proves injectivity of `fromCoinvariants`. The inverse
is the stated equivalence. Under it the projection of $d(x)$ to $C(K)$
is exactly $C(q)(x)$.

`neutralEquiv` derives the right exactness hypothesis under the following
geometric assumptions over an algebraically closed field, with $X$
irreducible, locally of finite type and topologically noetherian.

* The morphism $q$ is a represented fppf quotient with smooth affine kernel
  $f:H\hookrightarrow J$ and $j:L\hookrightarrow H$ is a `NeutralInclusion`.
* The relation map factors as $W\xrightarrow{p}L\to H\to J$.
* Both $q$ and $p$ admit a `ReductionAtlas`.

Indeed `ker_eq_neutral_range` gives the image of $C(L)$, and the second
atlas gives surjectivity from $C(W)$ to $C(L)$. `neutral_projection`
records the projection formula for this equivalence.

This is an explicit version of the presentation argument for induced tori
in Ngô, *Fibration de Hitchin et endoscopie*, Lemmas 6.5–6.6, as used for
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3. It
does not assert that the group schemes, coordinates, degree map or lifting
charts exist for a given cameral cover.
