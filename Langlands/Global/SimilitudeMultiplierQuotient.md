# The multiplier quotient of the norm-one torus

`sliceMultiplierQuotient` takes the norm-one adelic target of the reduced
norm and multiplier map and divides by the kernel of `sliceTargetMultiplier`.
It carries the quotient topology. This topology is Hausdorff because the
kernel is closed. The induced continuous injection into the adelic points
of the multiplicative group sends `rationalMultiplierImage` into the
principal subgroup. Discreteness follows by taking the preimage of this
discrete subgroup.

`HasOpenRationalImage` records that a homomorphism $p:A\to X$ is continuous
and open, that $p(\Gamma)=\Delta\cap p(A)$, and that every rational coset
in $X$ meets the image. Here $X$ is commutative. To descend these properties
through $q:X\to X/\ker\pi$, suppose every element of the kernel belongs to
$(\Delta\cap\ker\pi)p(A)$. If $q(p(x))=q(d)$ for $d\in\Delta$, write
$p(x)d^{-1}=e p(z)$ with $e\in\Delta\cap\ker\pi$. Then $p(xz^{-1})=ed$
is rational and has the desired class. The original rational image property
lifts this element to $\Gamma$. Coset coverage descends by surjectivity
of $q$, which is also continuous and open.

The two final theorems apply this argument to `sliceMultiplierMap` and
`twistSliceMultiplierMap`. The original properties follow from the
norm-multiplier map results in `SimilitudeSliceRationalImage` and
`SimilitudeAdelicNormMultiplierImage`. The hypothesis on the kernel is
`exists_mul_sliceMap_inv_mem_multiplierFiber`, using openness and finite
local surjectivity for the two homomorphisms separately.
