# Height exponents on interval centre spaces

`HeightIntervalChart` records ordered intervals of positive lengths and ranks together with a bijection from the original block indices to their slots. `parameter` writes the exponents of `IntervalParameterSlice` in that block order. The real part is the centred offset within the interval, and the imaginary part is the corresponding coordinate in `IntervalCentreSpace`. This is a change of indexing for use with `HasHeightReflection`.

Each coordinate varies continuously. Reading one imaginary part in each interval recovers the centre, giving injectivity. Reversing all intervals at once implements negative complex conjugation. Each interval embeds in the set of blocks, so every absolute real part is bounded by the number of blocks.

For at least two intervals `finrank_intervalCentreSpace` gives positive dimension. A singleton has subsingleton preimage by injectivity, hence Haar measure zero. The same holds for any absolutely continuous measure on the centre space, proving `map_singleton_eq_zero` for its pushforward. For one interval the slice is a subsingleton. `parameter_one` applies `eq_intervalExponent_of_subsingleton` after identifying the slots with a single finite ordinal, giving the full list of centred real offsets up to permutation.

`exists_parameter_reflection` chooses the permutation for all centre points simultaneously. The permutation reverses each interval in its slot coordinates, so it depends only on the chart. Specializing to any one centre point gives `parameter_reflection`.
