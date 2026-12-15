# Transfer of a joint archimedean test

`KPArchRadial.jointTransfer` extends the weighted substitution of `KPArchMatchingOperator` to an ordinary function on the product of the infinite linear groups. The function can depend jointly on the matrix coordinates. The formula uses `kpArchTensor` for the weights, then evaluates the function on the tuple of substituted matrices.

By `jointTransfer_assembly`, on the product of the local covers the weight is the product of the individual weights. This follows from anti-genuineness and `kpArchTensor_assembly`. Multiplying the adelic lift by a coefficient leaves every matrix unchanged and multiplies the result by the inverse character.

The map from the product of the local covers to the tuple of substituted matrices is proper. Each projection is an open continuous surjective homomorphism with finite kernel, and each substitution is proper. Properness passes to composites and products. Consequently the pullback of a continuous test is continuous after multiplication by the weights, and continuity descends along the open quotient `kpArchAssembly`. For a compactly supported test the image under assembly of the preimage of its closed support is compact and contains the support of the transfer. These facts imply integrability for any Borel Haar measure on the pure archimedean subgroup.
