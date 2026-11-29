# The arithmetic Fourier transform of the constant sheaf

For a nontrivial additive character \(\psi\), `arithmeticFourier_constant`
identifies the transform of the constant unit with \(i_* E(-1)[-1]\),
where \(i\) is the rational origin on the dual line. This is the
rank-one constant-sheaf case of Laumon 1987, Proposition (1.2.2.2),
p. 142, with the input shifted back by one.

The open complement of the origin is the basic open of the dual
coordinate. Its restriction of the transformed complex vanishes by
`isZero_arithmeticFourier_constant_punctured`. Open–closed localization
makes the unit \(K \to Ri_* Li^* K\) invertible. The bounded constructible
pullback and proper pushforward comparisons transport this isomorphism
to the bounded constructible category. The fibre calculation
`arithmeticFourier_constant_originFibre` identifies \(Li^*K\) with
\(E(-1)[-1]\). All these operations take place over the finite field.
