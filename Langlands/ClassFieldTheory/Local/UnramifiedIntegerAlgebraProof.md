# Finite freeness and étaleness of unramified integer algebras

`localIntegerAlgebra_finite` gives finiteness of the supplied integer
extension. Its torsion-freeness over the base discrete valuation ring
then gives freeness.

Since the ramification factor is one, the extension of the base
maximal ideal is exactly the upper maximal ideal. The residue fields are
finite and their extension is separable. The local criterion
`Algebra.FormallyUnramified.of_map_maximalIdeal` applies. The integer
algebra is of finite presentation over the Noetherian base, and is flat
by freeness, so it is étale.

The integer extension supplies coefficient rings for unramified group
models in the setting of J. Tits, *Reductive groups over local fields*,
§1.10, pp. 36–37, and §3.8.1, p. 55.
