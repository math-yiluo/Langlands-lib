# Pulling back cocycle data along morphisms of complex schemes

The statement `ProperAlgebraicCocycleSectionsStatement` concerns a scheme `R`
over `Spec ℂ` with a Zariski cover `U : ι → R.left.Opens`, a family `g a b` of
matrices of regular functions on `U a ⊓ U b`, indexed by finite types `κ a`,
satisfying the regular matrix cocycle conditions (`IsRegularMatrixCocycle`),
and holomorphic coordinate vectors `v a` on the complex points of `U a`
satisfying the holomorphic cocycle law (`IsHolomorphicCocycleSection`). This
module pulls such data back along a morphism `p : X ⟶ R` of schemes over
`Spec ℂ`, and shows that two members of the cover that meet carry the same
number of coordinates.

## Ranks

`card_le_card_of_isRegularMatrixCocycle` states: if `g` is a regular matrix
cocycle and `U a ⊓ U b` has a point, then `Fintype.card (κ a) ≤
Fintype.card (κ b)`. `card_eq_card_of_isRegularMatrixCocycle` gives, under the
same hypotheses, `Nat.card (κ a) = Nat.card (κ b)`.

Proof. Put `W = U a ⊓ U b ⊓ U a`; it contains the given point, so its ring of
regular functions `Γ(X, W)` is nontrivial (`Scheme.component_nontrivial`). The
cocycle condition for the indices `a, b, a`, together with `g a a = 1` and the
fact that restriction maps the identity matrix to the identity matrix, says
that the restriction of `g a b` to `W` times the restriction of `g b a` to `W`
is the identity matrix. So the linear map `Γ(X, W)^(κ b) → Γ(X, W)^(κ a)`
given by the restriction of `g a b` (`Matrix.mulVecLin`) is surjective, with
the restriction of `g b a` giving preimages. Over a nontrivial commutative ring
a surjective linear map between finite free modules can only decrease the rank
(`card_le_of_surjective`), so `card (κ a) ≤ card (κ b)`. The equality follows
by applying the inequality to `a, b` and to `b, a`.

## Pullback of the data

Fix `p : X ⟶ R` in `Over (Spec ℂ)`. In the namespace `CocyclePullback`:

- `cover p U a` is the preimage `p.left ⁻¹ᵁ U a`. `iSup_cover` states that if
  `⨆ a, U a = ⊤` then `⨆ a, cover p U a = ⊤`, since every point of `X` maps
  into some `U a`.
- `matrix p g a b` is the matrix `g a b` with each entry mapped by the ring map
  `p.left.app (U a ⊓ U b)`. Its entries lie in the regular functions on
  `cover p U a ⊓ cover p U b`, which is the preimage of `U a ⊓ U b` by
  definition. `isRegularMatrixCocycle_matrix` states that if `g` is a regular
  matrix cocycle on `U`, then `matrix p g` is a regular matrix cocycle on
  `cover p U`.
- `sectionPullback p W f`, for a holomorphic function `f` on the complex points
  of a Zariski open `W` of `R`, is the composite of `f` with the map induced by
  `p` on complex points, a holomorphic function on the complex points of
  `p.left ⁻¹ᵁ W`. `sectionPullback_apply` records its value at a point.
- `vector p v a k` is `sectionPullback p (U a) (v a k)`.
  `isHolomorphicCocycleSection_vector` states that if `v` satisfies the
  holomorphic cocycle law for `g` on `U`, then `vector p v` satisfies it for
  `matrix p g` on `cover p U`.
- `evalAt y` is the ring homomorphism evaluating holomorphic functions on an
  open set of complex points at a point `y` of it.

Proofs. The cocycle conditions are transported by the ring maps of `p`: they
send `1` to `1` and products of matrices to products (`Matrix.map_mul`), and
they commute with restriction (naturality of `p.left.app`), so restricting a
mapped matrix is mapping the restricted matrix.

`sectionPullback` is holomorphic at each point `y`: the function `f` agrees
near the image of `y` with a function `G` that is complex analytic there
(`complexHolomorphicLocal`). The composite of `G` with the map on complex
points is complex analytic at `y` (`IsComplexAnalyticAt.pullback`), and the
agreement pulls back to a neighbourhood of `y` by continuity of the map on
complex points.

For the holomorphic cocycle law, both sides are evaluated at a complex point
`y` of `cover p U a ⊓ cover p U b`. Evaluation `evalAt` is a ring homomorphism,
so it commutes with the matrix–vector product (`RingHom.map_mulVec`). The value
of `vector p v` at `y` is the value of `v` at the image `y'` of `y` in
`U a ⊓ U b`, and the value at `y` of the analytification of a pulled-back
regular function `p.left.app (U a ⊓ U b) c` is the value at `y'` of the
analytification of `c` (`complexLocalValue_map`). So the law at `y` is the law
for `v` at `y'`.

## Provenance

Pulling back a vector bundle given by transition functions, and a section of
it given in the trivializations, is the standard construction of the inverse
image of a locally free sheaf. Its use here is to reduce the comparison of
global sections in proper GAGA (SGA 1, Exposé XII, Corollaire 4.3; Serre,
*Géométrie algébrique et géométrie analytique* (1956), §19, Propositions
14–15) from a smooth proper complex scheme to its connected components. The
rank statement is the invariance of rank of a vector bundle on overlapping
trivializations, through invariant basis number over a nonzero ring.
