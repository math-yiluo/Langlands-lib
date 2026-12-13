# Continuous axial factors of signed denominators

The identities here implement the root-product step of `CayleySignedDenominatorStatement`. By `realRootSign_mul_weylDenominator`, each real-root factor in the signed denominator is the norm of the ordinary factor. The latter is real, so taking the norm leaves its square unchanged. The cover equation gives the product of root characters for the square of the cover coordinate. For a character value $z$ one has

$$z(1-z^{-1})^2=-(1-z)(1-z^{-1}).$$

Thus `weylDiscriminant_eq_rootProduct` gives the square of the signed denominator as $(-1)^{|P|}$ times the discriminant. Nonvanishing of the signed denominator implies regularity because no individual root factor can then be zero.

For the division formula let a root have character value one at the base point and value $tc$ on the infinitesimal parameter. Choose its positive orientation, replacing $c$ by $-c$ when necessary. Write $b$ for this oriented rate. The exponential character formula gives the ordinary factor

$$1-\exp(-tb)=t b\,\operatorname{dslope}(\exp,0)(-tb).$$

The divided difference is continuous and equals one at the origin. A real root therefore contributes $|t|$ times a continuous norm, and any other root contributes $t$ times a continuous complex function. Multiply the remaining function by the cover coordinate and all other signed factors. This constructs a continuous quotient, nonzero at zero if the other positive roots have character values different from one.
