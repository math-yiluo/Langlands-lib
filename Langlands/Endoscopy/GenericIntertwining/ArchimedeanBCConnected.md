# Connectedness in types B and C over the complex numbers

`bcConnected` proves connectedness of the split symplectic and odd
special orthogonal point groups in their matrix subgroup topologies, in
every rank including zero.

The proof applies `ComplexClassical.bc_connectedSpace` to the family and rank.
In `ComplexClassicalConnected`, Cartan decomposition reduces connectedness to
the compact factor. Left multiplication by an element of the identity component
then puts this factor in the diagonal torus, which is connected.
