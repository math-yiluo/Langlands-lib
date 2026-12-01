# The Hasse kernel in type E₈ over number fields

`numberFieldTypeE8Hasse` proves `NumberFieldTypeE8HasseStatement.{u}` for every
universe `u`. Let `F` be a number field and `G` an affine, locally finite-type,
simply connected, absolutely almost-simple group over `F` with Tits index data
numbered by `CartanMatrix.E 8`. A cocycle of `G` on a finite Galois field cover
of `F` is trivial if its pullback to the full cover is trivial at every place
of `F`.

The proof applies `numberFieldTypeE8Hasse_of_totallyComplex_of_quadraticSplitting`
to `numberFieldTotallyComplexTypeE8` and `numberFieldTypeE8QuadraticSplittingHasse`.
Over a totally complex `F`, the first theorem gives triviality directly. If `F`
has a real place, the reduction adjoins a square root of `−1` to obtain a totally
complex quadratic extension `E/F`. The first theorem gives quasi-splitness and
triviality of all finite Galois cocycles for the base change `G_E`. The second
theorem then gives triviality of the original cocycle over `F` from its local
triviality. [Reduction](NumberFieldTypeE8HasseReduction.md) ·
[Totally complex case](NumberFieldTypeE8TotallyComplexProof.md) ·
[Real-place step](NumberFieldTypeE8QuadraticSplittingHasseProof.md)
