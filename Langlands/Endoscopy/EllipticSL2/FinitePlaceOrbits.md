# Three presentations of the elliptic orbital sum at a finite place

Work over a p-adic field `F` with nonsquare `d` and the norm-one torus
of the resulting quadratic field. Fix a `FiniteSheets.Normalization` with
nontrivial additive character, scalar `t` and Borel Haar measures on SL₂ and
the torus. `Orbits` chooses a non-norm `u` and quotient measures for both
rational classes at every regular point. `CompatibleOrbits` requires the
centralizer measures to agree with the transported torus measure and the
quotients to be compatible with the group and centralizer measures.
`orbits_nonempty` obtains these choices from `Normalization.exists_orbits`.

A `Sheet F w` specifies how to read a target test over `w`. The ordinary
case has weight one. A point of the root cover projecting to `w` has
weight `liftSign`. An auxiliary point `y` with Hilbert map equal to `w`
has weight `ρ y`. In the auxiliary case one supplies a continuous unit-valued
complex character `ρ`, a scale `s` in the base field units, a character `χ`
restricting to the norm sign on scalars (`IsChi`) and a torus character `θ`
whose pullback cancels `rootParameter χ` everywhere. The projection equalities
are part of the input. `Sheet.read_eq` evaluates the corresponding ordinary,
genuine or auxiliary test as its ordinary value times this nonzero weight.

At `w` with nonzero imaginary coordinate, `Sheet.orbital` uses the two
actual orbit quotients. It takes the ordinary sum with the norm weight of
`t`, the root sum or the auxiliary sum, always using the residue-normalized
absolute value and the p-adic lambda factor. `orbital_eq_read` applies the
three transfer criteria of `PadicTransfer` to the normalized transfer itself,
using `auxiliaryComparison_lift` in the auxiliary case. Thus `orbital_eq`
gives its ordinary transfer value times the same weight as for the target.
On the common pullback `auxiliary_eq_root` also compares the two lifted
orbital sums directly by `auxiliaryOrbitSum_eq`. The factor from the root
sum to the auxiliary sum is `auxiliaryMu`, the product of the lift sign and
`ρ` evaluated on the respective lifts.
