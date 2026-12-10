# Properness of twisted conjugation over compact regular sets

`Langlands.RealReductive.twistedOrbitProper` proves
`Langlands.RealReductive.TwistedOrbitProperStatement n` for every `n`.

## Proof

Write `u = t J`, `y = x⁻¹` and `v = (x⁻¹ t θ(x)) J`. The identity `J² = 1` follows
from `σ(1) = 1`. Since `t` is unitary, so is `u`. The twisted norm of `t` is `u²`,
and the twisted conjugation equation becomes `v = y u y*`. This equation gives
`y u² = v (v*)⁻¹ y`. For `z = (y*)⁻¹`, it also gives `v⁻¹ = z u⁻¹ z*` and
`z u² = (v*)⁻¹ v z`.

For fixed `u` and `v`, let `B` be the matrix on the left of the conjugator in the
intertwining equation, and let `b` be `u` or `u⁻¹` in the congruence equation. If a matrix
`X` satisfies `X u² = B X` and `X b X* = 0`, then `X = 0`. In fact, `b⁻¹` commutes with
the regular matrix `u²`, so `Langlands.BaseChange.exists_eq_sum_pow_of_commute` writes
`b⁻¹ = P(u²)` for a polynomial `P`. The intertwining equation gives
`X b⁻¹ = P(B) X`. Thus `X X* = (X b⁻¹) b X* = 0`, and the matrix `C*` identity gives
`X = 0`.

With `u` and `v` varying over the compact sets supplied by the hypotheses, consider the
closed subset of their product with the matrix unit sphere on which the intertwining
equation holds. On that compact set `‖X b X*‖` is strictly positive by the preceding
argument. The minimum of its range with `1` adjoined is positive. Rescaling any nonzero
conjugating matrix to unit norm therefore bounds its norm squared by a constant times
the norm of the target of the congruence. Apply the estimate to `y` with target `v` and
to `z` with target `v⁻¹`. Both sets of targets are compact. This bounds `x` and `x⁻¹`
in the matrix norm.

The unit group is closed in the product of matrix spaces recording a unit and its
inverse. Thus the closed inverse image of a compact set of targets, over the given
compact set of parameters, lies in a compact set. The map on the domain with the
parameters restricted to that compact set is proper by the compact-preimage criterion.
It is a closed map, so its image, the union of the twisted classes, is closed.

## Source

Clozel and Labesse, *Changement de base pour les représentations cohomologiques de certains
groupes unitaires*, Astérisque 257 (1999), proof of Théorème A.1.1, printed p. 121, uses
the closedness of twisted orbits in the Lefschetz orbital integral calculation. The
uniform properness argument above is a direct matrix argument. The retained source is
`clozel-labesse-1999-appendix-a-unitary-base-change`, SHA-256
`3e5ba5854fd694b2344043845c5aa7bb7e9a5c6af1234fe38c4c30968e3de3e5`.
