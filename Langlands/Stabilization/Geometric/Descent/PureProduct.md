# A global product of pure families

`TupleSystem.Comparisons` records a compatible change of chart for each
global index at each place. It also records that for each fixed global index
the finite levels in these charts agree with those of the base index almost
everywhere. The equality is heterogeneous because each level is written with
its own local index. `Comparisons.localize` uses the adjustments to obtain
localizations of the entire family with the prescribed closure maps and with
coordinate projections as the index maps.

Assuming `LocalAlgebraicPointDensityStatement`, `TupleSystem.comparisons`
constructs these data when every finite index set is a singleton and the
chart covers are isomorphisms. At a finite place the chosen section of any
local index is the global base index. The base representative therefore
matches every local representative. Use a comparison with unit change as
an auxiliary reference. For each global index `finite_adjusted` gives a
family of adjusted charts, with levels agreeing almost everywhere with the
reference. Identify the local indices by uniqueness to apply this result.
Transitivity then compares each family with the family chosen for the base
index. At an infinite place, `exists_adjusted` suffices with the global
representative given by the section at that place.

`global_of_local_inputs` proves `GlobalKGroupExistenceStatement` **assuming**
the density statement and existence of reductive integral models for
unramified groups over nonarchimedean local fields. Use the given simply
connected derived group as its own cover. Take `Classes` as local indices.
The local quotients are finite and are singletons at finite places, so their
product is finite. Apply `exists_tuples` with `derivedImageRealPlaces`, then
choose pure charts using `Representatives.charts`. The neutral global chart
retains the original component exactly. The comparison construction yields
localizations whose combined index map is the identity. Finally
`KGroupAssembly.exists_of_localizations` constructs the global group and
realizes its specified levels by reductive models at every unramified place.
The construction does not need the quasi-split hypothesis separately.
