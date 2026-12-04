# Admissibility of irreducible representations of covered standard Levis

`kpLeviInduction_obj_isAdmissible` proves that normalized induction from a
covered standard Levi to a larger covered standard Levi preserves
admissibility. The relative parabolic quotient is compact and the Levi
projection is continuous, so the general admissibility theorem for
normalized induction applies after transport along the continuous
identification of the smaller Levi with a subgroup of the larger one.

`kpStandardLevi_isAdmissible_of_isIrreducible` assumes the covered cuspidal
theory statement `KPLeviCuspidalTheoryStatement`. Its cuspidal embedding
conclusion places an irreducible smooth representation of a covered
standard Levi inside the induction of an irreducible cuspidal
representation of a smaller covered standard Levi. That cuspidal
representation is admissible by `isAdmissible_of_isKPStandardCuspidal`,
its induction is admissible by the first theorem, and a subrepresentation
of an admissible representation is admissible.

## Source

Kaplan and Szpruch, *A note on the representation theory of central
extensions of reductive p-adic groups*, §3, Theorem 3.3, printed p. 4368.
