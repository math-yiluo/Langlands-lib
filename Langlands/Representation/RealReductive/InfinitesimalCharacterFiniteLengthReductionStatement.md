# Reduction of finite length to finiteness of irreducibles

`Langlands.RealReductive.InfinitesimalCharacterFinitenessStatement` isolates the
first conclusion of `InfinitesimalCharacterFiniteLengthStatement`. For every
inner-type real reductive group and every specified action of the center by
scalars, a list indexed by `Fin m` covers the irreducible
`(𝔤_ℂ, K)`-modules with that action. Intertwining linear equivalences identify
each irreducible with an entry in the list. The vector spaces in the list and
those it classifies lie in the same universe.

`Langlands.RealReductive.InfinitesimalCharacterFiniteLengthReductionStatement`
asserts that this first conclusion implies the full statement. The second
conclusion is the ascending and descending chain conditions on stable
subspaces of every admissible module with the specified scalar action.
Wallach's theorem supplies the first conclusion. The reduction uses the
multiplicities of finitely many `K`-types to detect irreducible subquotients.

Source — Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
Theorem 5.5.6, pp. 155–156.
