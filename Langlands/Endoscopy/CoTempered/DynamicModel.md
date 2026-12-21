# Classical Levi data from a defining cocharacter

Let \(D\) identify the rational points of a connected reductive group
over the nonarchimedean local field \(F\) with a topological group \(G\).
Fix a subgroup \(P\) of \(G\) with `ClassicalLevi` data \(L\) over a
field \(E\) equipped with an \(F\)-algebra structure.
`ClassicalLevi.DynamicModel` asks for a cocharacter \(\chi\) whose dynamic
parabolic, centralizer and contracting subgroup have point images
\(P,L.M,L.U\). It also requires that the value at every \(t\in F^\times\),
read in the Levi coordinates, be \((tI_k,1)\) with the given embedding
of scalars into \(E\).

## Construction of the rational data

`DynamicModel.nonempty_rationalData` assumes a coatom in the finite
subsets of the chart's simple roots and a rational conjugation matching
all three of its standard subgroups with the given ones. It proves
existence of `ClassicalLevi.RationalData` as follows.

1. `RepresentedParabolic.exists_dynamicParabolicDatum` supplies the actual
   parabolic, Levi and geometric unipotent radical with their inclusion
   maps, multiplication isomorphism and functorial range equalities.
   Evaluating these equalities on the base gives the point comparisons.
2. The Levi is connected reductive. Choose a full split component by
   `splitComponentStatement`. Its composite with the Levi inclusion into
   the ambient group admits a lift of \(\chi\) by
   `IsSplitComponent.exists_cocharacter_factor_of_dynamicCentralizer`.
   This uses the representation of the centralizer by a closed immersion.
3. The composite with the lift equals \(\chi\) itself. Associativity of
   evaluation gives the required scalar formula, and substituting the
   equality identifies the contracted subgroup with the radical.

## Conjugation

When \(G\) is a topological group, `ClassicalLevi.conjugate` transports
its semidirect decomposition and the closed radical along conjugation.
The coordinates on the new Levi apply inverse conjugation first.
`DynamicModel.conjugate` composes the cocharacter with the corresponding
inner automorphism of the group scheme. Functoriality carries each
of the three dynamic point subgroups to its conjugate. In the scalar
formula inverse conjugation cancels this inner automorphism.
`DynamicModel.nonempty_conjugate` therefore needs the comparison with a
standard coatom only for the original three subgroups.

These are internal deductions from `RationalRealization`, the represented
parabolic and split component results above, and the conjugation results
in `GroupScheme.Dynamic.Functoriality` and `Aubert.General.ConjugateParabolic`.
They do not assert that any particular matrix stabilizer is maximal.
