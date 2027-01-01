# Common position lists for the leading centralizer

`leadingPositionsStatement` applies `LeadingPositions.leadingPositions_of_inputs`.
In each field, `facetPositionDescentReduction` combines `facetSubgroupCarry`
with `facetTameRepresentative`. The first gives a rational subgroup element
taking the translate into the changed chart. The second supplies a tame
position with the same root values and heights on rational characters.
Galois stability of the transported bounds then gives admissibility at
the original depth.

The two applications of `facetAcross`, one in each field order, cover
the two lattice supports separately.
Starting from a translate in either support, the absolute bound gives a
geometric move by the leading centralizer. Descent gives a rational move
to an admissible position \(w\). The paired moves from `facetAcross` use this
same \(w\) and keep the original translate in the associated double coset.

The grade map at this position is the composite
\[
  u.\mathrm{grade}(w,d) \longrightarrow s.\mathrm{grade}(w,d)
  \xrightarrow{\ \sim\ } t.\mathrm{grade}(v,d).
\]
The first arrow includes the centralizer grade in the changed ambient
chart. The second is the common additive equivalence induced by inverse
adjoint action. Restriction of the lattice coordinates identifies this
composite with the embedding in each `LeadingMove`. Fullness of the compact
subgroups and `facetExtensionStatement` identify the corresponding fixers.

The reduction tests equality of double cosets by the existence of a
rational centralizer move between their positions. Applying `facetAcross`
in both orders to the centralizer charts makes this test equivalent over
the two fields. Finiteness follows from the closed orbit of the toral
leading lift and compactness of the lattice. Thus `PositionList.exists_paired`
can select representatives on both sides with one finite index set,
retaining the common position and grade map at each index.
