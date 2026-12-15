# Two-sided finite level of a linear tensor

Given a homomorphism to a restricted product, `kpTraceTensorTwoSidedLevel` is the subgroup whose coordinates preserve each factor by left and right translation. It is open for a continuous homomorphism when the factors are compactly supported, agree cofinitely with the indicators of the prescribed subgroups, and are locally constant at each coordinate where the homomorphism can be nontrivial.

The proof constructs an open box around one. For a locally constant factor, compact support gives a uniform right translation neighborhood by `kpTrace_local_right_level`. Applying the same lemma after inversion gives a left translation neighborhood. At a coordinate with the indicator as factor, local constancy makes the prescribed subgroup open and one can take that entire subgroup. If the homomorphism has trivial coordinate one can take the full space. The resulting box is open by `RestrictedProduct.isOpen_coordinateBox`, and its preimage lies in the subgroup.

`kpTrace_linearTensor_level` uses the finite adelic inclusion and the restricted product coordinates of the matrix group. The infinite coordinates of this inclusion are trivial by `adelicHomeomorph_ofFinite`. Hence the pullback of the tensor to the adelic group scheme has a common open finite level on both sides.
