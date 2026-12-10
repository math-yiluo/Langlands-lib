# The constant-coefficient Laplacian of a nondegenerate bilinear form

The operator `bilinFormLaplacian` contracts the second Fréchet derivative with the inverse bilinear form. It sums the Hessian evaluated on a basis and its dual for the form, with the dual vector in the first slot.

The proof of basis independence expands the second slot in the new basis and exchanges the two finite sums. Pairing with a left dual basis vector recovers the corresponding coordinate, which identifies the coefficient sum in the first slot with the new dual basis vector. This is the dual-basis transformation also used for the inverse-form tensor in `LieCasimir`. The argument uses multilinearity and applies to vector-valued functions.
