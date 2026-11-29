# A compatible ultrametric norm from the left regular representation

The maximum norm of the entries of a square matrix over an ultrametric field is submultiplicative. Each entry of a product is a sum of products, and its norm is bounded by the largest norm of a summand. The left regular matrix homomorphism is injective because left multiplication determines the image of the identity. Pulling back the entrywise norm therefore gives a normed algebra structure.

Let the field be complete, nontrivially normed and ultrametric, and let the algebra carry its module topology and a chosen finite basis. The pulled-back topology of the left regular norm in that basis is the module topology. The construction retains the supplied topology definitionally, so compact sets and Schwartz–Bruhat functions can be used directly with the norm. When the basis is nonempty, `leftRegularAlgebraNorm` proves `LeftRegularAlgebraNormStatement`: the maximum of the norms of a unit and its inverse equals the left regular matrix size `glNorm` in that basis, which is the size used in the conjugator estimate.

This gives the norm on the original algebra for the matrix-size method of Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VIII §2, printed pp. 95–96.
