# Surjectivity of the shifted Harish-Chandra map

The Leibniz rule differentiates an ordered product by replacing each
letter in turn by its derivative. The average over permutations has the
same rule because each permutation reindexes the sum over positions.
Applied to adjoint differentiation, this shows that symmetrizing a
homogeneous invariant gives an element that commutes with every Lie
generator and hence lies in the enveloping center.

The Weyl action on the Cartan dual induces degree-preserving pullbacks
of polynomials. Thus each homogeneous component of an invariant
polynomial is invariant. Chevalley restriction lifts the leading
component to a homogeneous adjoint invariant in the same degree. Its
symmetrization has shifted Cartan projection with that leading component,
by `SortedWeightBasis.component_shiftedProjection_symmetrize`.
Subtracting this image strictly lowers the degree bound. Induction
gives surjectivity. Together with `harishChandraMap_injective` and the
Verma congruence, this proves `harishChandraIsomorphism_of_chevalley`.

The isomorphism and shift are those of Knapp, *Representation Theory
of Semisimple Groups* (1986), §VIII.5, Theorem 8.18 and (8.33), printed
pp. 223–224. The homogeneous lifting argument uses Chevalley
restriction as in Etingof, *Representations of Lie Groups*, Lecture 10,
Theorems 10.1 and 10.4.
