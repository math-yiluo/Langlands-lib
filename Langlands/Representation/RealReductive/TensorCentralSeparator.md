# A central element with image in a specified tensor block

`exists_tensorCentralSeparator` uses the tensor identity of `HighestWeightTensorIdentity` for a scalar central action tensored with a finite weight basis. Weyl stability of the finite weight list follows from `CartanModuleWeights`. Assume also that the tensor product is locally finite under the center.

For the desired character $ψ$, form a product $z$ of central elements separating $ψ$ from each distinct character on the shifted list. Thus $ψ(z)≠0$ and all other characters on the list vanish at $z$. By the tensor identity on the joint spectrum, the generalized eigenspace of $z$ at $ψ(z)$ is exactly the joint block. If $n$ is the size of the weight basis, the annihilating polynomial supplied by the same identity divides $(X-ψ(z))^n X^n$. Consequently $z^n$ sends the entire tensor product into this block and still has nonzero value at $ψ$. This supplies the image condition in `MirrorTensorNonvanishing`.
