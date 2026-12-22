# Compatible central translations and the transfer scalar

This is a consequence of the relative normalization and the regular transfer formula of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–4, pp. 29–35. It uses `LocalMatching` for a nonarchimedean field and the pullback convention of `CentralTranslation`. Write $P_z f(x)=f(zx)$ and use $P_z^*$ for its transpose.

## Computing the scalar

`Compatible A z w` means that multiplication by $w$ preserves the indicated strong regularity condition, that multiplication by $z$ identifies the two source matching loci, and that translating both arguments of the bifactor by $(w,z)$ leaves its value unchanged. This describes what is required of the norm and relative factor data. No classification of central points satisfying these conditions is asserted.

For any matching pair $x=(\delta_1,\gamma)$ and its translate $tx$, the quotient

$$c(t)=\Delta(tx)\Delta(x)^{-1}$$

is independent of $x$. Indeed, the factor ratios at $tx,tr$ and $x,r$ agree for any match $r$. `factor` and `scalar_eq` prove this for `Compatible.scalar`. If there are no pairs at all, the definition selects $1$. `mul` and `scalar_mul` give the product law, including that case. `extended` proves the equality on the zero extensions of the factors.

## Functions and distributions

`representatives` transports a transversal of the rational conjugacy classes. `row_apply` compares it to the independently chosen transversal at the new row. A rational conjugation contributes opposite character powers in the factor and orbital integral. The component index is unchanged, as is the common twist constant. The translation identity for the source orbital integral uses `Measures X z`. Empty rows give zero sums.

For characteristic zero, a transfer $L$ satisfying the matching equations and a determining set of target rows, `transfer` and `transpose` prove

$$P_w L=c(t)L P_z,\qquad L^* P_w^*=c(t) P_z^* L^*.$$

The proof evaluates on the regular rows, passes to the quotient by determination and applies the complex linear dual. `transfer_withMes` and `transpose_withDualMes` give the same equations with the Haar lines and their duals in the chosen measures. The transpose here acts on the full dual. Restriction to geometric support requires the corresponding support assertions.

For $z=1$ and $w$ in the image of $c_1\in C_1(F)$, `kernel_compatible` proves the required conditions from the given character law of the factor, and `kernel_scalar` gives $\lambda_1(c_1)^{-1}$ whenever there is a matching pair. Independently of matching, `kernel_stableMap` proves that the operator on the stable quotient is multiplication by this inverse character.
