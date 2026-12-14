# Restricting an operator in an away frame

For an away Weil frame on a regular module, `awayOperatorEquiv` takes the tensor-linear equivalence from `primeEquivOfAway` at a retained place and regards it as a linear equivalence over the prime field completion. Equivariance for tensors with first entry one gives scalar linearity. Tensors with second entry one give the left action formula.

The equivalence is compatible with evaluation of an arbitrary adelic tensor at that place by `tateEval_awayFrame_eq`. If a rational endomorphism sends the framed unit to the frame value of an adelic tensor, its prime Tate action sends the local framed unit to the local image of that tensor. This follows from functoriality of Tate evaluation on rational homomorphisms. `awayOperatorEquiv_right_place` factors the evaluation through the actual completion before identifying it with the corresponding $\ell$-adic field.
