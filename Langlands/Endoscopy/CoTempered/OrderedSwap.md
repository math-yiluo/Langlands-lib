# Ordered transfer on both sides of the block exchange

`OrderedSwapStatement` is a derived reduction for the use of AGIKMS
§1.10 and §§5–6 in the scalar local intertwining relation. Fix the local
system, group, field data, packet coordinates, Aubert family and models.
Assume the ordered Aubert, image and lifting statements, `TemperedInput`,
the trivial split endpoint, and the assignment, sign and virtual
character identities for the family.

`OrderedSwap.Data` makes the following comparisons on this system.

* The duality comes from the models. Each co-tempered row up to the
  specified degree has `OrderedData`, including the exchange on the
  packet components and the ordered endoscopic cuts.
* Choose index-two reflections for even orthogonal keys other than
  split O(0). The shift uses the reflection precisely on representatives
  outside the determinant kernel. For each such tempered key within the
  degree bound, assume bijective full pairing, injective connected labels,
  stability under determinant twist and the description of the fibers of
  restriction by the twist. These hypotheses describe classes and their
  restrictions. The determinant sign rule on the packet is a deduction.
* On each original tempered pair related by a determinant twist in an
  assigned even orthogonal row, assume the common terminal computation
  `TerminalDeterminant.Pair` in the coordinates of that row.
* `Parabolic` gives the unpaired field and operator comparisons, GL
  sources, signed lifts, countability, ordered residual geometry and
  the full orbital formulas with the trace normalization of
  `OrderedLevi.Orbital`. It is used for every presentation in range on
  the co-tempered side, and on the tempered side for the matching
  one-block presentations. `MatchedInductions` compares the two sides
  for every prescribed matching of blocks and residual keys.

The conclusions are ECR2 at the given group for all its co-tempered
parameters, `SwapAnalysis` on the same operators, and co-temperedness
with product ECR for the residual parameter of every presentation in
range. These comparisons still require the stated analytic and geometric
inputs. They are one step in the scalar argument.
