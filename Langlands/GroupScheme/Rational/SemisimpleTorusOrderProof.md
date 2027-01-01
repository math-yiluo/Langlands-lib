# A permutation determinant for the torus order

`Langlands.GroupScheme.semisimpleTorusOrder` proves
`SemisimpleTorusOrderStatement`. Its proof combines the character-lattice
formula `torusOrder` with `SemisimpleTorusOrder.simple_fixed_count`.

Factor the split torus through its centralizer \(T\). Since \(T\) centralizes
itself and contains the split torus, its own centralizer is \(T\). This lets
us apply the maximal torus base change theorem over a finite Galois field
splitting \(T\). The group is still semisimple over this extension.

Choose a reduced root datum there and use the base selected by the given
cocharacter. The simple roots are independent and span the root lattice.
`splitSemisimpleRootDatum` gives finite index of this lattice in the
character lattice. Consequently the number of simple roots equals the
rank of the character lattice, which is \(\dim\operatorname{Lie}(T)\) by the
split torus dimension formula and invariance under extension of scalars.

The lemma `determinant_of_permuted_family` numbers this independent family
and chooses a basis with the same index set. Write \(g\) for the map sending
the basis to the family and \(U\) for the permutation on that basis. If \(F\)
is Frobenius on the character lattice, the equation \(Fg=gU\) yields
\[
   \det(qI-F)\det(g)=\det(g)\det(qI-U).
\]
Independence implies injectivity of \(g\), so its determinant can be
cancelled in \(\mathbb Z\). Transposing gives the permutation matrix in the
convention used by the statement. Reindexing preserves the fixed points.
The torus order formula now gives the absolute value of this determinant,
and the fixed-point count gives the required number of simple relative
roots of multiplicity one.
