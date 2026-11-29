# Inclusion of units and centralizers for an algebra slice

For a closed subalgebra \(B\) of a topological algebra \(A\), the map
\(B^\times\to A^\times\) is a closed embedding. A unit of \(A\) lies in
the image precisely when its value and its inverse both lie in \(B\).
The proof identifies the image with this closed two-coordinate subset
and verifies continuity in the unit value and inverse coordinates.

For \(X\in B\), suppose every ambient unit centralizing \(X\) has its
value in \(B\). Its inverse also centralizes \(X\), so both coordinates
lie in \(B\). `sliceConjugationCentralizerEquiv` is the resulting continuous
multiplicative equivalence of slice and ambient centralizers. The forward
map is the inclusion, and `conjugationCentralizer_eq_map_unitsMap`
expresses the ambient centralizer as the subgroup image.

This comparison implements the common centralizer needed to compare
orbital integrals in the ambient group and the centralizer of a
semisimple element. See Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups* (AMS, 1999), Corollary 2.3,
printed pp. 14–15, and Lemma 3.9, printed pp. 23–25.
