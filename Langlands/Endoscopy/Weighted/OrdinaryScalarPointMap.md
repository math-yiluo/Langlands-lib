# Root points under a change of coefficient field

Given a split pinning over a field $k$ and a field isomorphism $\varphi:k\to K$,
`RootPointMap.scalar` compares it with `baseChangeAlong` on the extended
group over $K$. The underlying homomorphism is extension of rational points.
The comparison retains the root indices. The transported base and the
root datum equivalence give the support and pairing identities, and
`baseChangeBasePoint_mem_subgroup` gives root subgroup preservation.

For a field extension, `cocharacter_extension` identifies the extension of
a cocharacter point followed by the torus inclusion with evaluation of the
extended cocharacter at the image of the unit, followed by the extended
inclusion. This follows by projecting from the pullback and identifying the
unit under the base change isomorphism for the multiplicative group. The
identification of field elements with global sections is natural in the
field map. Specializing to the coroots gives the remaining field of `scalar`.

## Pinnings over a common base

Let $S$ be an affine group scheme over a field $F$ and $P$ be Galois pinning
data for $S$ over $k$. For an $F$-algebra equivalence $\sigma:k\to K$,
`exists_scalar` supplies Galois pinning data $Q$ over $K$ and a root point
map from the split pinning of $P$ to that of $Q$. On geometric points of
$S$ its homomorphism is the change of coefficients by $\sigma$.

To construct $Q$, transport the extended pinning on $(S_k)_K$ along the
inverse tower isomorphism to $S_K$, using the corresponding isomorphism for
the torus. `ofTorusIso` gives the second root point map, which is composed
with `scalar`. Projecting the tower isomorphism and the extended point to
$S$ gives the specified map of geometric points. No equivariance assertion
for the resulting root bijection is needed for this construction.
