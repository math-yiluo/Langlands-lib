# Lie action on the two-block dual exterior inclusion

`TranslationSplit.RealDualExteriorDerivative` states the restriction formula for the contragredient exterior Lie action with a common trace twist. Let the two ordered coordinate sets have sizes $a,b$. Suppose $X^t$ preserves both coordinate subspaces, the diagonal restrictions of $X$ are $Y,Z$, and $\operatorname{tr} X=\operatorname{tr} Y+\operatorname{tr} Z$. For any degrees $p,q$ and $c\in\mathbb C$, put

$$D_r(A)=-\bigl(d\wedge^r(A)\bigr)^*+c\operatorname{tr}(A)\,1.$$

Here the star is the algebraic dual. Then the inclusion $J$ from the tensor product of dual exterior powers into the dual exterior power of degree $p+q$ satisfies

$$J(D_p(Y)\otimes 1+1\otimes D_q(Z))=D_{p+q}(X)J.$$

The trace hypothesis allows the coordinate sets to omit ambient coordinates. `shiftedLie_eq` identifies this matrix formula with the Lie action of `HighestStep.shiftedWedgePair` using `realOrdinaryLieMatrix`.

This is an infinitesimal consequence of `dualInclusion_pull` in `RealDualExteriorSplit`. The curve $1+tX$ preserves the required transpose condition and restricts to $1+tY$ and $1+tZ$. The proof differentiates after testing by linear functionals. Finite-dimensional biduality and `hasDerivAt_exteriorPower_map` give the derivative of pullback, while expansion in a basis of the first factor reduces the tensor product rule to scalar differentiation. Uniqueness of the derivative gives the formula on pure tensors for the untwisted pullback derivative. Negating, adding the two scalar contributions and using tensor induction gives `dualInclusion_lie`, from which `realDualExteriorDerivative` follows.
