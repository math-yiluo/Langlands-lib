# The finite-place Speh datum from a one-point interval contribution

The theorem `generalLinearResidualIntervalDatumReduction` in
`Langlands.Automorphic.DiscreteHeckeIsolation` proves
`GeneralLinearResidualIntervalDatumReductionStatement`.

Fix a realization of a noncuspidal irreducible closed invariant subspace `P` of
canonical `L²([GL_{r+1}])`. The intersection of `P` with the full almost-everywhere
cuspidal subspace is closed and invariant. It is zero by irreducibility and the
cuspidal exclusion. The class of a cuspidal numerator vector under the realization
map belongs to this intersection, so injectivity implies that the vector has
zero projection to `Q`. The proof applies
`cuspidalSupportExistence_of_cuspidal_projection_eq_zero` and then
`cuspidalSupportUniqueness` to show that any datum of `Q` has at least two blocks.

The interval datum hypothesis supplies a datum of `Q` with its block indices
identified with the disjoint union of the positions in the intervals.
`subsingleton_intervalParameterSlice_iff` forces a single interval, and
`eq_intervalExponent_of_subsingleton` identifies its parameters with the
exponents defining `spehBlockCharacter`. The index equivalence shows that the
length of the interval equals the original number of blocks, hence exceeds one.
Finally, the proof uses `Multiset.map_map` and `Multiset.map_univ_val_equiv` to
transport the equality of block classes to the multiset equality. The witness
for the base cusp is the normalized cusp of the single interval.
