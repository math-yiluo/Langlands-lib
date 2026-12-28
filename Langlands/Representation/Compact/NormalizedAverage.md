# Normalized averages over a compact subgroup

Let `ρ : Representation k G V` be smooth in the sense of `Langlands.IsSmooth`,
so each vector is fixed by some open subgroup. For a compact subgroup `A`
with `InvertibleProOrder k A`, `normalizedAverage ρ hρ A hc ha` is a linear
endomorphism of `V`. The ambient group is any topological group. The field,
ambient group and module may lie in independent universes. The subgroup may
have empty interior. There is no topology on the coefficients or the module.

The model is the canonical equivariant projector onto fixed vectors in
G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group
in characteristic distinct from p*, arXiv:2010.06462v3, §3.3, p. 8, last
paragraph, with smoothness and the pro-order hypothesis as in §3.1, p. 7.
Registered source `henniart-vigneras-2010-06462-v3`, PDF SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
The source uses compact open subgroups of a locally profinite group. The
extension to arbitrary compact subgroups and the finite-sum proofs below
follow by restricting smooth actions and counting. They use the constructions
of `Langlands.Representation.Compact.CharZeroAverage` whose types are already
independent of characteristic, including `CharZero.orbitMean` and its left
and right invariance lemmas.

## Evaluation and independence of level

For `x : V`, the stabilizer in `A` contains the inverse image of an open
subgroup of `G` fixing `x`. Thus it is open. Orbit-stabilizer gives both
`finite_restrictedOrbit` and `isUnit_card_restrictedOrbit`, by compactness
and the open-subgroup index criterion respectively. `normalizedAverage_orbit`
evaluates the projector at `x` as the sum of the distinct vectors in `A x`
divided by the size of that orbit.

`orbitMean_eq_sum_quotient` and `normalizedAverage_quotient` give a second
formula. For **any** open subgroup `U` of `A` fixing `x` and representatives
`s` of the left cosets, it is

\[
  [A:U]^{-1}\sum_{b\in A/U}\rho(s(b))x .
\]

All choices of `s` and all such levels give the same answer since each sum
equals the orbit mean. Open normal levels exist by the clopen neighborhood
lemma applied to the open stabilizer. For the equality of the formulas,
`finiteMean_comp_of_isUnit` shows that an equivariant map of finite sets to
a transitive set preserves the normalized sum under pullback when the source
cardinality is a unit. Translation identifies the fibers. Both the sum and
the cardinality acquire the same factor, the fiber size, which is a unit
because it divides the source cardinality. Here the map sends a coset to the
corresponding translate of `x`.

`normalizedAverage_finiteQuotient` sums over any finite discrete continuous
quotient through which the orbit map factors. The proof uses the kernel as
level and reindexes by the first isomorphism theorem. For a finite discrete
subgroup `normalizedAverage_finite` sums over all its elements. In particular
this applies to finite subgroups in Hausdorff groups.

## Operator laws

For additivity one may use the intersection of two fixing subgroups as a
common level. For homogeneity one may keep the same level. Both identities
then follow from linearity of each action map and the finite sum.
`normalizedAverage_fixed` and `normalizedAverage_apply` express left and right
invariance. `map_normalizedAverage_const` evaluates any linear map constant
on the orbit at its average, by summing that constant and cancelling the
unit orbit size. In particular `normalizedAverage_id` holds on fixed vectors.
This yields `normalizedAverage_isProj`, `normalizedAverage_range` with image
`fixedVectors ρ A`, and `normalizedAverage_idempotent`.

For `normalizedAverage_natural`, compose the intertwiner with the target
projector. This composite is constant on each source orbit by right invariance.
The intertwiner sends the source mean to a fixed vector, so the target
projection fixes that image. The characteristic-zero compact open operator
is recovered by definitional equality (`normalizedAverage_eq_charZero`).
