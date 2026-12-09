# Realization of positive Riemann forms on complex periods

The theorem `complexRiemannFormRealization` proves
`ComplexRiemannFormRealizationStatement` by applying
`complexRiemannFormRealization_of_appellHumbert` to
`complexAppellHumbertWeil` and `complexAppellHumbertPositiveMultiple`.

The reduction uses the positive Appell–Humbert form with alternating part
`E = −R`, where `R` is the given Riemann form on the period lattice. The
positive-multiple theorem gives `N > 0` and an ample line bundle `M` with
Appell–Humbert data of alternating part `N E`. The Weil comparison computes
the finite Weil values of the Mumford map `φ_M` from `N E` with a sign `σ`.

At level `N` the formula is trivial, so Weil nondegeneracy implies that `φ_M`
kills the `N`-torsion. Thus `φ_M = N μ` for a homomorphism `μ` to the dual.
The finite Weil transition from level `nN` to level `n` gives the Weil formula
for `μ` with exponent form `E`. Polarization division over `ℂ` realizes `μ` as
the Mumford map of an ample line bundle `L`. Since `E = −R`, the formula for
`L` has exponent form `R` and sign `−σ`, one of `1` and `−1`.

The source is D. Mumford, *Abelian Varieties* (1970), §2 for the
Appell–Humbert data, §3 for the Lefschetz embedding and Chow comparison, and
§24, Theorem 1 and the computation following it, for the Weil formula.
