# Cyclic descent for crystalline coordinates

`CrystalFrame.realization_injective` upgrades injectivity over $\mathbf Q_p$ to injectivity over the frame field $J$ when the period multiplier $N$ satisfies $d\sigma(N)=Nd$ for a unit $d$. This is the identity obtained by rotating a cyclically ordered product. Here $\sigma$ acts on tensor coefficients.

The argument is algebraic. The identity extends from $N$ to the rational image by induction on the Frobenius algebra, since the center commutes with $d$ and is fixed. Semilinearity then shows that the kernel of the realization is stable under coefficient Frobenius.

`cyclicTensor_injective` proves descent for such kernels. Choose a rational basis of the source algebra and normalize one nonzero coordinate of a putative kernel vector to one. The sum `cyclicTensorSum` of the translates over one period remains in the kernel. Its chosen coordinate is the positive period, nonzero in characteristic zero. The sum is invariant by cyclic permutation, so `rTensor_mem_range_of_fixed` over the rationals places it in the image of the tensor product with the fixed field $\mathbf Q_p$. This contradicts injectivity there. The proof uses only the cyclic algebra conditions on the frame extension.
