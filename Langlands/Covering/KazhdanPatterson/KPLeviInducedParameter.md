# Induced parameters of a discrete Levi summand

For a genuine discrete summand `S` on the covered Levi quotient,
`LeviSummand.parameters` chooses a family on all finite places, independently
of the finite set excluded from a spectral comparison.

At a tame place where a spherical Levi model exists, evaluation at the
identity identifies the fixed space of its normalized induction with the
Levi fixed line (`kpLeviInducedFixedEquiv`). The induction is admissible.
`exists_localizedInduction` takes the standard parameter on this line for
one uniformizer. By `tameModelParameter_uniformizer` it works for every
uniformizer. Where no tame model is available, `inducedParameter` uses the
all-ones tuple without claiming a local identification.

For a proper block shape under the first Mezo assumption, `sphericalModels`
gives the needed models at cofinitely many places among the tame ones.
Thus `induces_parameters` proves the local induction condition outside
any prescribed finite set, up to finitely many exceptions. With compact
adelic quotient and the stated continuous comparison isomorphisms of
completions, `leviParameter` applies `KPLeviParameter.of_leviSummand` to
obtain a parameter of the genuine block system. This is an internal
consequence of the spherical restriction and induced fixed-space results.
