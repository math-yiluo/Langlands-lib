# Twisted conjugacy in the compact unitary group

`Langlands.RealReductive.twistedConjugacyInK` proves
`Langlands.RealReductive.TwistedConjugacyInKStatement n` for every `n`.

## Proof

The identity `σ(1) = 1` gives `J² = 1`. The Hermitian matrix `J` therefore determines a
self-adjoint unit `j` whose inverse is itself. Right multiplication by `j` sends the
twisted conjugate of `k` by `x` to `y (k j) y*` with `y = x⁻¹`. The products `k j`
and `k' j` are unitary.

For unitary `u` and `v` with `v = y u y*`, taking the inverse adjoint of the congruence
gives `v = (y*)⁻¹ u y⁻¹`. Comparing these two expressions yields
`u (y* y) u⁻¹ = (y* y)⁻¹`. Take `p` to be the nonnegative square root of `y* y`
from the continuous functional calculus. Its square is a unit, so `p` is a unit.
Both `u p u⁻¹` and `p⁻¹` are nonnegative and have the same square. Uniqueness of the
nonnegative square root gives `u p u⁻¹ = p⁻¹`, hence `p⁻¹ u p⁻¹ = u`.
Now `b = y p⁻¹` is unitary by `p² = y* y`, and `b u b* = y u y* = v`.
The inverse of `b` supplies the compact twisted conjugator after undoing right
translation by `j`.

## Source

Clozel and Labesse, *Changement de base pour les représentations cohomologiques de certains
groupes unitaires*, Astérisque 257 (1999), proof of Théorème A.1.1, printed p. 121, uses
the compact twisted conjugacy assertion in the Lefschetz orbital integral calculation.
The matrix argument here derives the assertion directly from polar decomposition.
The retained source is `clozel-labesse-1999-appendix-a-unitary-base-change`, SHA-256
`3e5ba5854fd694b2344043845c5aa7bb7e9a5c6af1234fe38c4c30968e3de3e5`.
