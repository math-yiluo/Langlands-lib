# Relative twisted Jacquet modules of external tensors

`relJacquetMap` descends an ambient intertwining map to the quotient by the
relative unipotent radical. An ambient equivalence induces an equivalence
`relJacquetCongr` because its inverse descends by the same construction.

For a block refinement, `relJacquetTensorEquiv` identifies the unnormalized
relative Jacquet action of an external tensor with the external tensor of the
factor Jacquet actions, in the nested coordinates of the flattened Levi.
The radical is the product of the block radicals. The proof compares the
coinvariant relations and uses the tensor product of the factor quotients.
On a pure tensor class the comparison is the tensor of the individual
quotient maps. The section of the relative parabolic has the factor block
diagonal embeddings as its coordinates, which gives equivariance.

`relJacquetTensorEquiv_comm` checks the descended intertwining operators on
these pure tensor classes. On these unnormalized relative Jacquet
quotients, which are the convention of this Library, the operator sends
the class of a vector to the class of its image under the ambient
intertwiner. Rogawski (1988), §3, uses the same descended operator on the
coinvariants, with the Levi action normalized by the inverse half modulus
of the unipotent radical; `TwistedLeviJacquetExactness` relates the two
actions. The tensor construction commutes with the descended operator
because the ambient operator acts factor by factor.

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*,
  Trans. Amer. Math. Soc. 309 (1988), 215–229, §3, printed p. 218.
  Literature ID `rogawski-1988-twisted-trace-paley-wiener`.
