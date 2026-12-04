# Transport of exponential Haar normalization to the matrix charts

The trace-density predicate for a real centralizer measures the preimage
of a matrix exponential box in the actual group. An exponential model
in a finite-dimensional algebra can compute this preimage if the matrix
projection is injective on the model group and identifies its Lie algebra
with the specified submodule of matrices.

`exists_normalized_traceHaar` transports the Haar measure from that model.
It maps a basis from the matrix submodule back to the model Lie algebra.
The exponential commutes with the algebra projection, so the two boxes
coincide under the group equivalence. The basis gives the same Gram
matrix of the real trace form on both sides. Conjugation preserves this
form, which also gives right invariance of the Haar measure.

`exists_normalized_traceHaar_borel` is the same result with the Borel
measurable structure on the matrix group chosen inside the proof, so that it
applies to a matrix group without a prescribed measurable structure.
