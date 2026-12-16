# Projecting the elliptic torus parameter

[Kaletha–Mezo, Lemma 6.10.6 and the diagram on pp. 79–80](https://arxiv.org/abs/2605.06922v1) take the preimage of a torus lift through the endoscopic embedding. They project an inverse parameter cocycle and a connected character to a common quotient. The calculations here give an explicit group model for those two steps with the sign blocks relevant to [AGIKMS, Appendix E.1, (ECR), item (3)](https://arxiv.org/abs/2410.13504v3). They use the real Weil group, the complex points of the dual groups, and an ordinary torus with one coordinate per nondistinguished pair. The formulas for the lifts specify the normalization being compared.

## Two preimages

Let $f$ be an `IsEllipticLift` and $\eta$ an `IsBlockMap` for signs $r$. Write $T$ for `torus m`, the subgroup of the full elliptic torus L-group defined by the last multiplier being one. The module proves

$$ f^{-1}(\operatorname{im}\eta)=T. $$

For this assertion `preimage` assumes the centralizer decomposition `RealEllipticInvolutionStatement`, complex orthogonal connectedness `ComplexOrthogonalConnectedStatement`, and the odd torus centralizer `RealEllipticComponentStatement`. Over the identity in the Weil group, `image` identifies the action of the block image in pair coordinates with the neutral centralizer. It translates the quadratic isometries of `component_eq` to the bilinear ones of `Proper` by polarization. On dual torus points `act_inl` computes the action as reciprocal scalings, and `scale_mem_iff` tests membership by the final multiplier. The lift of $(1,w)$ is already in the image by `IsBlockMap.factor` at the full half-sum weights. Cancelling it proves the assertion over every Weil element.

## The connected lift and the shift

`RealEllipticProjectionStatement` states existence of an injective group homomorphism $\iota$ from $T$ into the product of the two odd special orthogonal groups with $W_{\mathbb R}$. It preserves the Weil element. In each block it acts by the corresponding normalized `parameter` at the weights $\rho_r$ followed by the ordinary pair scalings of that block. Here $\rho_r$ counts weakly later ordinary indices of the same sign. This module leaves existence of $\iota$ as a proposition.

Let $d$ be `EllipticCross.shift r`, counting strictly later indices of the other sign. Thus $\rho_r+d=\rho_G$ by `rho_add_shift`. `translate` is the automorphism of $T$ multiplying the dual part at $w$ by the cocycle of `ellipticSection d`. Multiplicativity uses the crossed homomorphism law, and surjectivity follows by dividing by the same cocycle at fixed $w$. Given the three specified lift formulas, `diagram` proves

$$ \eta(\iota(\operatorname{translate}_r(x)))= f(x) \quad (x\in T). $$

The two scalar twists on each block cancel, the ordinary angular powers add, and the last pair gives the two signed axis characters under the swap. Combining the diagram with the first preimage and injectivity of $\eta$ yields `connected_preimage`, namely $\eta^{-1}(\operatorname{im} f)=\operatorname{im}\iota$. For any weights $b$ with last entry zero, `projected` gives the two torus sections of weights $b$ and $b+d$. For $b=k-\rho_G$ with strictly decreasing positive ordinary weights and final weight zero in $k$, `connected_parameter` recovers `sourceParameter r k` from the connected torus section of weights $k-\rho_r$.

## Common quotient

`compound` concerns the class in `EllipticCompound.Dual` formed from the inverse frequency of $(r,b)$ and the connected character of weight $b+d$ pulled back along any continuous homomorphism to the ordinary circles. Multiplication by `anti` of the common integral weight of $b$ leaves the quotient class unchanged. This gives the same class with sign $r$, zero ordinary weight on the inverse side, and connected weight $d$. The quotient computation itself only sees ordinary coordinates. The last-weight hypothesis enters when interpreting the frequencies as Weil sections via `EllipticWeil.normal_inverse` and `projected`.

The group formulas and quotient calculation do not identify the chosen lifts with those from pinned transfer data or establish the analytic transfer identity.
