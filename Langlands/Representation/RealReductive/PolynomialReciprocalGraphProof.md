# Differentiating the successive reciprocal equations

`polynomialReciprocalGraph` uses induction on the partial products. Evaluation of the next factor is substitution in a polynomial map, and multiplication is real bilinear. The same induction gives complex $C^1$ regularity, using the assumed complex smoothness of the factors. Taking affine functionals and imposing the two types of scalar equations preserves both properties.

Consider a variation in the kernel of the residual derivative. At a step with $ds_i=0$, differentiating $a_i-s_i=0$ gives $da_i=0$ directly. Differentiating $s_i a_i=1$ gives $s_i\,da_i=0$ and $s_i$ is nonzero by that same equation. The product rule now gives $dT_{i+1}=M_i(a_i)dT_i$. Since $ds_i$ is a linear functional of $dT_i$, starting with $dT_0=0$ forces successively every $dT_i$ and $da_i$ to vanish.

The derivative in the arguments alone is therefore injective. It is an endomorphism of a finite-dimensional space, so is invertible. Applying `ContDiffAt.implicitFunction` to the residual map gives the section through the prescribed solution.
