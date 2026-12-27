# Proof of Levi transfer at O(0)

The theorem `leviEndpoint` proves `LeviEndpointStatement`. Throughout, the
residual key of the presentation is the split even orthogonal group of
dimension zero, and `TrivialEndpoint` makes its group of points a
subsingleton.

**Point index and row index.** Since every point equals the identity, the
identity subgroup is the whole group, so `pointIndex` is one. The row index
is computed from the kind of the residual group: the fields `kind` and
`group_eq` of the packet table reduce it to the kind of
`Index.splitEven 0`, which is even orthogonal, with index two.

**Zero determinant (`zero_det`).** The field `degree` of the packet table
says that the dimensions of the blocks of the residual parameter sum
to the degree of the residual key, here zero. Each good block has strictly
positive dimension (`family.pos`) and lies among the blocks of the
parameter, so it would contribute a positive summand to a zero sum. Hence
there are no good blocks, every `s` is zero, and its determinant is zero.

**Component zero (`component`).** The only point is the identity, which
lies in the identity subgroup, so its component is zero.

**Support.** By `ECR.Spectrum.support_of_component`, it suffices that no
point has component different from the determinant of `s`; both are zero.

**`DetCompatible` at the identity (`twist`, `action`, `compatible`).** The
determinant twist is the identity on irreducibles. Its trace identity is
immediate on the component zero; a test supported on a nonzero component
vanishes, because every point has component zero, so the identity also
holds there. The packet action uses the identity permutation of
occurrences; labels are preserved, and the weight rule follows from the
zero determinant. On each inducing representation the identity linear
equivalence intertwines, since the parity character of the component of
every point is one, and it commutes with the shifted operator because the
tensor product of identities is the identity. Together with the component
tests from `Tempered.residualSpectrum` and the equality of the component of
the identity with the determinant of `s`, these data give
`DetCompatible` for the unshifted representative `1`.

**Product identity.** Given signed lifts, involutive block twists and
`LeviCycles.Formula` at the representative `1`, the theorem
`LeviCycles.Formula.matched` supplies a `LeviProduct.Matching`, with a GL
test `f` and a sample `g` whose stable value is nonzero. For each inducing
class `c`, `leviSigned` gives a scalar `z c` such that the paired extension
at `w` and the class `[s]` equals `z c` times `U.levi w c`. This comparison
operator is the signed GL operator `U.signed w` tensored with the identity
on the residual representation.

The product identity is witnessed by the representative `1`, which is
allowed by its first alternative, and by the `DetCompatible` property
above. For a residual test satisfying the support condition, the matching
provides the residual transfer tests `k`. Applying `LeviProduct.factor`
to the normalization at `f` and `g` expresses the paired trace as the
signed GL trace `F.glTrace U w f` times the residual sum weighted by the
packet signs and the scalars `z c`.
The matching identifies this signed GL trace with the nonzero stable
value at `g`. Cancelling that value on both sides identifies the weighted
residual sum with `∑ j, (D.E p.residual s).value (k j)`. Substituting this
equality in `LeviProduct.factor` for an arbitrary GL test gives the
required factorization. The residual sum retains the reciprocal of the
row index two throughout.
