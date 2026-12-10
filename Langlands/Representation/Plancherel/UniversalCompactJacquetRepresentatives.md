# Compact-picture specializations of universal Jacquet representatives

Let `G` be a locally compact nonarchimedean group, `P = M ⋉ U` a
semidirect decomposition with `P` and `U` closed and continuous Levi
projection, and `K` a compact open subgroup with `G = PK`. Fix a smooth
complex representation of `M` and an indexed family of continuous positive
norm homomorphisms on `M`. `CompactUniversalSpecializationStatement` says
that a universal induced section specializes to a polynomial compact-picture
family on the characters of the common norm quotient. Each constant
compact-picture family has one universal lift that works at every character.

The actual universal induced carrier uses coefficients in the tensor of the
regular character algebra with the original complex representation.
`compactSpecialization` specializes those coefficients and restricts to the
fixed compact picture. One open stabilizer works throughout this family.
Its compact-picture values have finite regular expansions, which give a
polynomial vector family by evaluation on finitely many compact cosets.

`liftCompactSection` lifts a fixed compact-picture input into the universal
induction. On the compact subgroup its values are the original values
tensored with the unit of the regular algebra. The positive half-modulus
and the pullback of each unramified character are trivial on `P ∩ K`.
Simultaneous scalar evaluation gives covariance there, and `G = PK`
extends the section by covariance.

`hasCompactSupport_universalChart` uses the closed projected support of the
universal section in the compact parabolic quotient. Suppose a Hausdorff
space maps homeomorphically to a subset of that quotient and the sampling
map to `G` represents this chart. If the projected support lies in the
chart, its pullback is a compact set supporting all specializations.
`specialize_scaledJacquetClass` descends specialization
through the relations for any output radical and evaluates the regular
scalar in an equality of classes.
