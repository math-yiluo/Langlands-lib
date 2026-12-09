# The Laumon–Deligne count over p-adic fields

The module `Langlands.Correspondence.HenniartLaumonDeligneProof` proves
`Langlands.Henniart.LaumonDeligneCountStatement` (module
`Langlands.Correspondence.HenniartLaumonDeligneStatement`) as `Langlands.Henniart.laumonDeligneCount`,
at all universes `u v` of the statement. The statement says: for a p-adic field `K` with
absolute ramification index `e` and `1 ≤ s < (k + 1) e`, the extended counts `T_K(k + 1, s)` and
`T_K(k + s + 1, s)` of unramified-twist orbits of irreducible Weil classes of torsion number one
and Swan exponent `s` agree.

This combined p-adic formulation is Proposition `prop:LD` of the route note
`operator-numerical-llc-route-2026-11-16` (`numerical-LLC-route.tex`), where it is input (I2) of
the numerical route to the local Langlands correspondence; the statement's Markdown page gives
its provenance. It combines two results of the literature: the equal-characteristic rank shift
`T_{E'}(d, s) = T_{E'}(d + s, s)` over Laurent-series fields, from Laumon's local Fourier
transform (Henniart (1988), §4.3, printed pp. 510–511), and the close-fields comparison
`T_K(d, s) = T_{κ((t))}(d, s)` for `s < d e` (Henniart (1988), §5.1, printed p. 512, after
Deligne (1984), §3.5, p. 144), applied in ranks `k + 1` and `k + s + 1`.

## Proof

The theorem is the implication `laumonDeligneCount_of_ladicTwistBijection`
(`Langlands.Correspondence.HenniartLaumonDeligneFromFourier`) applied to
`laumonLadicTwistBijection` (`Langlands.Correspondence.HenniartLadicTwistBijectionProof`). That
implication composes `laumonNumerical_of_ladicTwistBijection`, which gives Laumon's numerical
statement over Laurent-series fields, with `laumonDeligneCount_of_laumonNumerical` (same module),
which applies it over the residue field `κ` of `K` at torsion number one and compares the counts
over `K` and over `κ((t))` in ranks `k + 1` and `k + s + 1` by the close-fields count comparison
`closeFieldsWeilTwistIrreducibleCount`.

The module imports `Langlands.Correspondence.HenniartLaumonNumericalProof`, which brings
`laumonLadicTwistBijection` and `Langlands.Correspondence.HenniartLaumonDeligneFromFourier`.

`#print axioms laumonDeligneCount` reports `propext`, `Classical.choice` and `Quot.sound`.
