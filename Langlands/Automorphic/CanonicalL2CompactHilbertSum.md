# Hilbert sum decomposition of the canonical `L²([G])` for a compact quotient

The module `Langlands.Automorphic.CanonicalL2CompactHilbertSum` (namespace
`Langlands.Automorphic.CanonicalL2`) proves one conditional theorem. Let `G` be a connected
reductive group over a number field `F`, with `[G]` compact. Assume the Hilbert sum decomposition
of `L²` of a compact positive rational quotient (the Library statement
`GroupSchemeCompactQuotientL2DecompositionStatement`). Then the canonical `L²([G])` is a Hilbert
sum of irreducible closed invariant subspaces.

The compactness hypothesis is stated for the positive rational quotient
`PositiveRationalQuotient F G (canonicalTorus F G) (canonicalComponent F G)`: the quotient of
`G(𝔸_F)` by the rational points and the positive real points of the canonical split component.
Its `L²` is identified with the canonical `L²([G])` by the Library's `canonicalL2Equiv` (module
`Langlands.Global.AdelicRestrictionSplitCentreCanonical`).

The intended application is to the unit group of a central division algebra over a number field,
whose adelic quotients are compact (Fujisaki's lemma). The decomposition is the starting point of
spectral arguments on `L²([G'])` for that group.

## Declaration

- `exists_isHilbertSum_irreducible_canonicalL2`: let `F` be a number field and `G` an affine group
  scheme over `F`, locally of finite type. Assume:
  - `hdec : GroupSchemeCompactQuotientL2DecompositionStatement`;
  - `hCST : CentralSplitTorusCharacterStatement`;
  - `hG : IsConnectedReductive G`;
  - the positive rational quotient for the canonical split component is compact.

  Then there are a type `J` and closed subspaces `P j` of `Lp ℂ 2 (canonicalMeasure F G)` such
  that each `P j` is an irreducible closed invariant subspace (`IsIrreducibleSubrepresentation`)
  of the right regular representation `canonicalL2RightAction F G hCST hG`, and the `P j` form an
  internal Hilbert sum: `IsHilbertSum ℂ (fun j => P j) (fun j => (P j).subtypeₗᵢ)`.

## Proof

The data required by `GroupSchemeCompactQuotientL2DecompositionStatement` for the canonical
component `canonicalComponent F G` come from the Library:

- injectivity of the character restriction (`canonical_characterRestrict_injective`) and
  finiteness of its index (`canonical_finiteIndex`);
- a splitting of the canonical torus over a finite type, and centrality, both from
  `isSplitComponent_canonicalComponent`;
- right invariance of Haar measure on the norm-one subgroup
  (`AdelicGroupPoints.normOneHaarRightInvariant`).

The statement then yields a set `A` of nonzero closed subspaces of `L²` of the positive rational
quotient. Each is invariant and irreducible for the right action
`haarQuotientL2BoundedRightAction`, which agrees pointwise with `quotientL2RightAction` by
definition, and together they form an internal Hilbert sum. The linear isometric equivalence
`canonicalL2Equiv F G` intertwines `quotientL2RightAction` with `canonicalL2RightAction F G hCST hG`
(`canonicalL2Equiv_rightAction`). Take `J = A` and `P j` the image of `j` under this equivalence.
The two conclusions are then `IsIrreducibleSubrepresentation.map_linearIsometryEquiv` and
`isHilbertSum_map_linearIsometryEquiv` (module `Langlands.Analysis.HilbertSumTransport`).

`compactSpace_divisionCanonicalPositiveQuotient` obtains the compactness input
for division units from `DivisionAlgebraUnitsCompactQuotientStatement`. It
applies the positive quotient clause with the character restriction and a
splitting of the canonical component.
