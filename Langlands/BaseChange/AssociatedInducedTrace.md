# Twisted distributions of associated inductions on one GL

`associatedInducedTwistedDistribution_eq` compares normalized parabolic
inductions of a family of irreducible admissible σ-pairs and of the
Weyl-transported family, with their induced twisting operators and one common
Borel Haar measure. It takes local integrability of irreducible twisted
characters as a premise.

The two induced representations have finite length by
`AllField.Classification.irreducibleProductFiniteLength`. Their local
twisted character values agree on the σ-regular set by
`exists_associatedInducedRegularValue`. The density comparison for
finite-length twisted distributions then gives equality on all
Schwartz–Bruhat tests.

This is the form, for one general linear factor and as an equality of twisted
distributions, of the associated-induction class identity
`i_{G N(w)} ∘ w = i_{G M(w)}` stated in the proof of Lemma 8.2 of Rogawski,
*Trace Paley–Wiener theorem in the twisted case* (1988). The proof here
compares the values given by the twisted induced character formula on the
regular set and uses their densities to compare the distributions.
