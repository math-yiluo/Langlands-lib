# Compact traces on Harish-Chandra intertwiners

The range of an intertwiner from a finite-dimensional compact representation
contains the compact orbit span of each of its values. For an admissible
Hilbert representation these values therefore lie in the Harish-Chandra
space. This identifies the intertwiners into the Hilbert space with those
into the Harish-Chandra module.

The proof of `compactTrace_harishChandraIntertwiners` chooses a basis of the
finite source and writes its action and twist as matrices. The matrix action
is continuous by continuity of its entries. Admissibility makes the resulting
matrix intertwiner space finite-dimensional, so the compact averaging trace
identity applies. Conjugating back to the original intertwiner space preserves
trace, and the matrix weight becomes the trace of the source operator
`α(k⁻¹) ∘ S`.
