# The induced diagram of the full Levi subset

The module `Langlands.Endoscopy.Nonstandard.FullLeviDiagram` (namespace
`Langlands.Endoscopy.Weighted.FullLevi`) supplies the combinatorial part of a
`StableLieFamily` (`Langlands.Endoscopy.Weighted.PairedLocal`) at the full
Levi subset `Set.univ` of a based root datum `D` with an action
`σ : Γ →* D.datum.Aut`. When the Levi subset is everything, every node of
the trivial root induction is the full root set, so the stable value reduces
to a single row.

## Definitions

- `identityRestriction σ S`: the identity of `D.X`, viewed as a restriction
  of parameters (`ParameterRestriction`) from the Levi subset `S` to itself;
  the action condition is witnessed by the identity element of the Levi Weyl
  group.
- `node_univ`: every node above `Set.univ` is `Set.univ`; hence the type of
  such nodes is a subsingleton (an instance).
- `fullDatum h R`: the induced datum (`InducedDatum`) at a node `R` above
  `Set.univ` that carries `D` itself, with the action `σ`, the Levi subset
  `Set.univ`, the identity restriction and the evident identification of
  indices; `h : IsLevi D σ Set.univ` is the Levi condition.
- `fullDiagram h`: the induced diagram of the trivial induction
  (`RootInduction.trivial h`) given by `fullDatum` at every row.

## Results

- `isEmpty_proper`: the full row has no proper induced parameters. The tower
  strictly decreases along proper parameters, while the child of the full row
  is again the full row, since nodes above `Set.univ` form a subsingleton.
- `positiveStable_eq_row`: for every stable Lie family `L` at `Set.univ`, the
  positive stable value at a parameter `p` is the positive value of the full
  row, `L.positiveStable p = L.positiveRow p (full h)`. This is
  `StableTower.stable_leaf` of the trivial tower, which applies because of
  `isEmpty_proper`.
- `identityRestriction_map`: the identity restriction maps every regular
  parameter to itself (compare representatives through `map_rep`).
