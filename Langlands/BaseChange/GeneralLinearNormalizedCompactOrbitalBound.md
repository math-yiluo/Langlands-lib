# Discriminant-normalized compact orbital masses on GL_n

Let `F` be a characteristic-zero nonarchimedean local field and `n` a natural
number. Fix a rational maximal torus `T` of `GL_n`, Borel Haar measures on
`GL_n(F)` and `T(F)`, and a compatible Borel measure on `T(F) \ GL_n(F)`.
For each compact open set `S` of invertible matrices,
`GeneralLinearNormalizedCompactOrbitalBoundStatement` bounds the quotient
measure of the preimage of `S` under `T(F)g ↦ g⁻¹tg`, multiplied by the square
root of the residue-normalized absolute Weyl discriminant. The bound is
uniform over the regular points `t` of `T(F)`.

`generalLinearNormalizedCompactOrbitalBound` uses the open embedding of the
invertible matrices into the full matrix algebra. The image of the test set
is compact and open, so its characteristic function is a Schwartz–Bruhat
test on the algebra. A regular semisimple element whose group centralizer
is the given torus has that same subgroup of units as its conjugation
stabilizer in the algebra. On this quotient the matrix coordinates of the
group orbital map equal the Lie algebra orbital map. The closed embedding
of the regular Lie orbit makes the preimage of the compact test set
compact. The integral of the characteristic function is therefore the
finite orbital mass.

The normalized compact-test estimate on the Lie algebra bounds this mass
times the square root of the Lie discriminant. The commutator discriminant
on a regular unit equals the group Weyl discriminant times
`det(g)^(n-1)`. The inverse square root of the absolute determinant factor
is bounded on the compact test set, and the determinant is constant along
conjugacy classes. This removes the determinant factor whenever the orbit
meets the test set. A disjoint orbit contributes zero.

The additive input is the fixed-Cartan compact-test bound in Harish-Chandra,
*Harmonic Analysis on Reductive p-adic Groups* (1970), Part VI §1, Theorem 13,
printed pp. 63–64 (PDF pp. 68–69).

For the group discriminant convention see Laurent Clozel, *Invariant harmonic
analysis on the Schwartz space of a reductive p-adic group* (1991), printed
p. 105 (PDF p. 116).
