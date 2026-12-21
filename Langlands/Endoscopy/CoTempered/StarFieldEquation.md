# The equation at an actual summand over the common field

`StarFieldEquationStatement` is the application of the induction for (⋆)
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §7, with the data of Definition 6.4.1 and Corollary
6.5.2. It is conditional on the indicated local models and comparison
results.

`StarFieldEquationLemmas` collects the parameter constructions, the
Jacquet induction results and the scalar reduction. Work with the packet
input at a group, its assigned Aubert family, packet coordinates, the
standard range and a common field. The Jacquet rows are required on the
co-tempered domain with these field choices. The Weil labels may use any
type equivalent to the irreducible basis at the common place.

Take a one-factor presentation in range, a realization of its counting
data, the standard rows at the chosen factor and the comparisons for
deletion of bad blocks. For every inducing occurrence the conclusion
provides inducing parameters, a source and a selection among the actual
summands. This selection satisfies (⋆), retains the common field and
segment choices, and has the inputs of Lemma 6.4.2 at its own label and
lengths. In particular `StarSelection` keeps the actual paired operator
for the subsequent use of the diagram. This assertion stops at (⋆).
