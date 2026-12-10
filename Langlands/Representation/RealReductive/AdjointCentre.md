# The kernel of the adjoint representation

For `R.IsConnectedRealPoints`, `adjoint_eq_one_iff_mem_center_of_connectedRealPoints` identifies the kernel of `R.adjoint` with the centre of `G`. The descended homomorphism `adjointQuotient` from `G ⧸ Subgroup.center G` to the group of real linear automorphisms of `R.lieAlgebra` is therefore injective under this hypothesis.

The proof uses the polynomial density of the identity component from `WeylDiscriminantPolynomial`. If `g` commutes with the identity component, compose the ambient linear map `x ↦ g x − x g` with each real linear functional. Each resulting polynomial vanishes on the identity component and hence on all of `G`. The dual separates points, so `g` is central.

An element acting trivially on the Lie algebra commutes with every exponential by `adjoint_eq_self_iff_commute` and `Commute.exp_right`. The exponentials generate a subgroup containing the identity component by `connectedComponentOfOne_le_closure_range_exp`. The converse uses `adjoint_eq_self_of_mem_center`, which differentiates commutation with the one-parameter subgroups. These two inclusions identify the kernel needed for the quotient map.
