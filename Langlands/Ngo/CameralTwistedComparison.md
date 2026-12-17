# The twisted Kostant centralizer and the cameral root subgroup

`CameralTwistedComparisonStatement` states the comparison of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Propositions 2.4.2 and 2.4.7
(pp. 33–37), on a pinned outer form. The description in frames uses Lemma
2.4.4. The statement assumes good characteristic for the split pinning,
an identification of its root datum with the datum of the toral twist,
compatible actions on the character lattices, and a descended Kostant pair.
The group on the Lie side is `KostantPair.centralizer`, the fibre of the
adjoint stabilizer group along the descended Kostant section. For any
fixed model and root subgroup it asks for a unique isomorphism from this
centralizer to the root subgroup satisfying the following normalization.

* Choose one split comparison on affine tests, normalized by
  `Cameral.IsComparison` at regular toral lifts. Use this same comparison
  in all frames.
* On an affine test with a frame and lift, write the lift in the lattice
  of the split pinning, using the specified isomorphism of root data.
  In `IsCameralEvaluation` the map $x$ is its algebra map into the test
  ring $C$. A section must come from a split centralizer point $z$ at the
  restriction of $x$ to the invariant algebra. The equation on underlying
  group elements uses the stabilizer inclusion and the inverse group chart.
* For every character, evaluate the split comparison on $z$ at $x$ and
  transport the resulting unit of $C$ to the test scheme. This must give
  the value in the twisted evaluation for the transported character.
  These frame equations include lifts above the discriminant.

The normalization expresses descent of the split comparison by recording
both the point of the group and all its character evaluations. The formula
for `groupElement` is the fibre point construction of
`Langlands.GroupScheme.SectionExtensionEquivarianceProof` applied to the
Kostant section. The comparison isomorphism itself is an existence and
uniqueness statement. The file proves that any isomorphism to a root model
transports the root realization property. Injectivity follows by cancelling
the isomorphism, and the inverse gives the reverse inclusion of ranges.
