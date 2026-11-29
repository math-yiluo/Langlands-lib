# A Galois overfield for finite families over a tower of number fields

This internal construction takes a tower of number fields \(F\subset E\), given
by the supplied algebra structure `Algebra F E`, a finite family `L i`
(`i : ι`) of number fields with algebra structures over \(F\), and a finite
family `M j` (`j : κ`) of number fields with algebra structures over \(E\). It
constructs one number field \(N\), Galois over \(F\) and over \(E\), into which
the tower and every member of both families embed compatibly.

## The structure

`TowerFamilyGaloisOverfield F E L M` records:

- the field `carrier` (\(N\)), in the universe of \(F\) and \(E\), and its
  number-field structure;
- algebra structures `F → N` and `E → N` with the scalar tower
  `IsScalarTower F E N`, so that the embedding of \(F\) factors through the
  supplied algebra map `F → E`;
- the Galois properties `IsGalois F N` and `IsGalois E N`;
- for every `i`, an algebra structure `L i → N` with the scalar tower
  `IsScalarTower F (L i) N`;
- for every `j`, an algebra structure `M j → N` with the scalar tower
  `IsScalarTower E (M j) N`.

All of them are instances. The upper embeddings respect the same embedded copy
of \(E\) that the base tower uses.

## The construction

`towerFamilyGaloisOverfield F E L M` assumes that \(F\), \(E\), every `L i` and
every `M j` are number fields and that `ι` and `κ` are finite. It proceeds in
two steps, both by the Library's `familyGaloisOverfield`.

1. Over \(E\), `familyGaloisOverfield E M` gives a number field \(U\), Galois
   over \(E\), with an \(E\)-embedding of every `M j`. The composite
   `F → E → U` makes \(U\) an \(F\)-algebra with `IsScalarTower F E U`.
2. Over \(F\), the family indexed by `Option ι`, with \(U\) at `none` and
   `L i` at `some i`, is again finite. `familyGaloisOverfield` gives a number
   field \(N\), Galois over \(F\), with \(F\)-embeddings of \(U\) and of every
   `L i`.

The algebra structure `E → N` is the composite `E → U → N`. The scalar tower
`F → E → N` follows from the towers `F → U → N` and `F → E → U` by composing
the algebra maps. Since \(N\) is Galois over \(F\) and \(F\subset E\subset N\)
is a scalar tower, Mathlib's `IsGalois.tower_top_of_isGalois` gives
`IsGalois E N`. The embedding of `M j` is the composite `M j → U → N`; its
scalar tower over \(E\) follows from `IsScalarTower E (M j) U`. The embeddings
of the `L i` and their towers over \(F\) are those of the second step.

The fields \(F\), \(E\), `L i`, `M j` and \(N\) lie in one universe. The
indexing types `ι` and `κ` lie in independent universes.

## Provenance

Derived field-theoretic infrastructure, extending the Library's
`familyGaloisOverfield` (a Galois overfield of one finite family over one base)
to two families over the two floors of a tower. Comparing relative Weil groups
attached to globalizations in Henniart's construction (Henniart 2000,
§§3.3–3.7) over \(F\) and over \(E\) needs one number field, Galois over both
\(F\) and \(E\), that contains the fields of both globalizations. This
structure packages such a field. No arithmetic assertion is made.
