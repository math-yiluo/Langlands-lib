# Transporting the centre component map to the algebraic closure

`regularGeometricComponentMap` proves `RegularGeometricComponentMapStatement`
(module `Langlands.Ngo.RegularGeometricComponentMap`). For a Lie point
\(x\) over a field extension \(K/k\), the statement compares the homomorphism
`geometricComponentMap` of geometric component groups, induced by the centre
map \(Z_K \to I_x\), with the map `centerToFibreComponents` at the extended
point \(a \circ x\) over the algebraic closure \(\bar K\), and asserts that it
is surjective in the regular case. The proof combines two results of the
Library: the naturality identity of `StabilizerCenterStatement`, proved by
`stabilizerCenter`, and the surjectivity of
`RegularCentralizerComponentsStatement`, proved by
`regularCentralizerComponents`.

## Three lemmas on connected components

- `components_of_iso`: an isomorphism \(e : H \cong H'\) of group schemes
  induces a bijection on the connected components of the underlying
  schemes. The map induced by \(e^{-1}\) is a left inverse, checked on a
  representative point of each component using \(e \circ e^{-1} = 1\); this
  gives injectivity, and the same fact for \(e^{-1}\) gives surjectivity.
- `components_square`: a commutative square \(f \circ e = d \circ g\) of
  group scheme morphisms gives the commutative square of the induced maps on
  connected components, again checked on a representative point.
- `geometric_square`: let \(f : Z \to H\) be a homomorphism of smooth affine
  group schemes over \(K\), and let \(g : Z' \to H'\) be a homomorphism over
  \(\bar K\), together with isomorphisms \(d\) and \(e\) from the base changes
  of \(Z\) and \(H\) to \(Z'\) and \(H'\) such that the base change of \(f\)
  followed by \(e\) equals \(d\) followed by \(g\). By
  `geometricComponentMap_apply` the homomorphism `geometricComponentMap K f`
  is the component map of the base change of \(f\) along the chosen algebraic
  closure, so `components_square` identifies it with the component map of
  \(g\) after the comparisons \(d\) and \(e\). Since both comparisons are
  bijective on components (`components_of_iso`), surjectivity of the
  component map of \(g\) gives surjectivity of `geometricComponentMap K f`:
  for a target component \(y\), a preimage of \(e(y)\) under the map of \(g\)
  is \(d(c)\) for some \(c\), and injectivity of \(e\) on components gives
  that \(c\) maps to \(y\).

## The main proof

`regularCentralizerComponents` applied to \(G\), the action \(b\) and the
hypothesis that \(b\) represents the adjoint action supplies the inclusion
`center G ≤ b.kernel`, which is the witness required by the statement, and
the surjectivity assertion for every point over an algebraically closed
field.

Given the centre \(z : Z \to G\), the field \(K\) and the point \(x\), the
proof applies `geometric_square` to \(f\), the centre map `centerToFibre`
at \(x\), and \(g\), the centre map at the extended point \(a \circ x\),
where \(a\) is `geometricTestMap k K`. The comparisons are the two
`pullbackComparison` isomorphisms named in the statement, one for the
stabilizer group and one for the centre. The required commutative square is
the naturality clause of `stabilizerCenter` for the change of parameter
scheme \(a\).

The first conjunct of the statement is the first output of
`geometric_square`. For the second, given a split pinning of the base change
of \(G\) to \(\bar K\), good characteristic for its base, and the dimension
of the stabilizer at \(a \circ x\) equal to the rank of the character lattice
of the pinning torus, the second clause of `regularCentralizerComponents` at
the algebraically closed field \(\bar K\) and the point \(a \circ x\) gives
surjectivity of the component map of the centre map at \(a \circ x\), which
`geometric_square` transfers to `geometricComponentMap`.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
