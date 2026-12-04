# Semisimplicity along intertwining maps

The module `Langlands.Representation.SemisimpleIntertwining` collects permanence properties of
semisimple representations of a monoid `G` over a field `k`, in the sense of Mathlib's
`Representation.IsSemisimpleRepresentation`: every subrepresentation has a complement. All
proofs pass to the module `ρ.asModule` over the monoid algebra `k[G]`, where
`Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule` identifies
semisimplicity of `ρ` with semisimplicity of `ρ.asModule`, and use Mathlib's results on
semisimple modules.

- `isSemisimpleRepresentation_of_injective`: if `f : V → W` is an injective linear map with
  `f (ρ g v) = σ g (f v)` and `σ` is semisimple, then `ρ` is semisimple (a submodule of a
  semisimple module is semisimple, `IsSemisimpleModule.of_injective`).
- `isSemisimpleRepresentation_of_surjective`: likewise for a surjective equivariant map from a
  semisimple `ρ` onto `σ` (`IsSemisimpleModule.of_surjective`).
- `isSemisimpleRepresentation_of_equiv`: semisimplicity passes along an equivalence
  `ρ.Equiv σ`.
- `isSemisimpleRepresentation_of_subquotient`: let `N` be a `ρ`-stable subspace and `p` a
  subspace of `N`. A representation `τ` on `N ⧸ p` for which the quotient map
  `N → N ⧸ p` is equivariant is semisimple when `ρ` is: the restriction of `ρ` to `N` is
  semisimple by the first item and `τ` is its equivariant image.
- `isSemisimpleRepresentation_directSum`: the direct sum `Representation.directSum τ` of
  semisimple representations is semisimple. Each summand maps onto a semisimple submodule of
  the direct sum over `k[G]`, and these submodules span it
  (`isSemisimpleModule_of_isSemisimpleModule_submodule'`).
- `isSemisimpleRepresentation_of_jointly_injective`: if finitely many equivariant linear maps
  `c i : V → W` into a semisimple `σ` have no common nonzero kernel vector, then `ρ` is
  semisimple; together they embed `ρ` into the direct sum of copies of `σ`.
- `complementedLattice_of_equiv_directSum`: a representation equivalent to a direct sum of
  semisimple representations is semisimple. It is stated with
  `ComplementedLattice (Subrepresentation _)`, the definition of
  `IsSemisimpleRepresentation`, for representations on additive commutative monoids that are
  modules over the field `k`, and with the additive and module structures as implicit
  arguments. The proof gives each space the additive group structure
  `Module.addCommMonoidToAddCommGroup k`, whose underlying additive monoid is the given one,
  and applies the two previous items. This form applies directly to direct sums of spaces
  whose additive structures are given by instances that are not syntactically derived from
  additive groups, such as quotient modules.
