# Twisted Frobenius on the Hodge form

`KottwitzTriple.HasHodgeLaw` gives the one-step and period laws for the Harris Hodge form over the unramified field. `hodge_law` proves both from matching of the norm.

Right multiplication by a similitude scales the form by its recorded multiplier, by the right adjoint formula. Coefficient Frobenius acts on the form values by Frobenius, as seen on pure tensors. Right multiplication by the given local point cancels its inverse in the twisted operator, proving the one-step identity. For a full period, right multiplication by the ordered norm cancels the iterated operator by `virtualLatticeNorm`. Applying the multiplier homomorphism to geometric conjugacy identifies the norm multiplier with the rational one. `FormLaw.map` transports both identities across an equivariant field embedding.
