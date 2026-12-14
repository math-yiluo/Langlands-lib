# Stable fixed dimensions

`Langlands.JacquetLanglands.HasStableFixedDimension` means that below some compact open subgroup the dimensions of all compact open fixed spaces are constant, with the dimension viewed in $\mathbb C$.

For an admissible complex representation of a Hausdorff locally compact totally disconnected nonarchimedean group, `HasCharacterValue.finite_of_one` proves that a local character value at the identity implies finite dimension and equals that dimension. The local value is understood in the distributional sense of `HasCharacterValue`.

Choose a compact open subgroup inside the neighborhood giving the local value. For each smaller compact open subgroup, the unit of its Hecke corner has integral one and support inside the neighborhood. Its distribution character therefore equals the given value. By `Character.distribution_cornerTestFunction` this is the trace of the identity on the fixed space. The resulting stability implies equality of the nested finite-dimensional fixed spaces. Every vector belongs to one of these spaces by smoothness, proving the claim.

This internal criterion allows a Jacquet character formula valid at the identity of the covered torus to determine the dimension of the Jacquet module.
