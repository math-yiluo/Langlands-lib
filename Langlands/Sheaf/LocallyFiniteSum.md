# The sheaf of locally finite families of sections

For a module sheaf `G` on a topological space and an index type `B`, a family
`s : B → G(U)` of sections over an open set `U` is locally finite (`IsLocallyFinite`) if every
point of `U` has an open neighbourhood on which all but finitely many members restrict to zero.
These families form a submodule (`submodule`), are stable under restriction
(`IsLocallyFinite.restrict`), and form a presheaf `presheaf B G` with componentwise
restriction. It is a sheaf (`isSheaf`): compatible families are glued member by member with
the sheaf property of `G`, and the glued family is locally finite because near a point of a
member of the cover it agrees with a locally finite family. `sheaf B G` is the resulting module
sheaf; it is the direct sum of `B` copies of `G` in the category of sheaves.

- `map B φ` applies a morphism of sheaves to every member; `functor B` is the resulting additive
  endofunctor of module sheaves.
- `exact_map`: locally finite families of an exact short complex of sheaves form an exact short
  complex. Near a point only finitely many members of a cycle are nonzero; local primitives of
  these are restricted to a common neighbourhood, and the other members of the primitive are
  zero. Exactness is checked with `TopologicalLocalExactness.exact_iff_locally`.
- `exists_finset_eq_zero` and `globalEquiv`: on a compact space a locally finite family of
  global sections has finite support, so global sections of `sheaf B G` are the finitely
  supported families `B →₀ G(⊤)`.
- `support_subset` and `isCSoft_sheaf`: the support of a finitely supported global family lies
  in the union of the supports of its members, and locally finite families of a `c`-soft sheaf
  form a `c`-soft sheaf. A germ along a compact set involves only finitely many members, by
  compactness; their germs lift to compactly supported global sections, and the lifts form a
  finitely supported family with compact support and the given germ.
