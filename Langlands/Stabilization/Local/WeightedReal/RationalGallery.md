# Propagation of rational bounds between chambers

`RationalGalleryStatement` reduces the rational operator hypothesis of
`RationalWeightStatement` to adjacent pairs and one base chamber. Fix a
root set $R$, subspace $a$ and spectral line $x+t\xi$ in the real
parameter space. The unitary maps $N_S$ have a common source and possibly
different targets for different chambers.

The scale in `HasRationalRay` is an upper bound for twice the sum of the
reciprocal absolute values of the roots in a denominator presentation of
the operator on the line. The roots are nonreal and counted with
multiplicity. The operator polynomial in the numerator has degree at most
the denominator degree. Cancellations are allowed.

Suppose one chamber has scale $L_0$ and every adjacent transition
$N_S N_T^{-1}$ has scale $L\ge 0$. Then each $N_S$ has scale at most
$L_0+(m-1)L$, where $m$ is the number of chambers. This conclusion is
uniform in the dimensions of the operator spaces. The existence of the
rational presentations with the specified bounds is a hypothesis.

This is an internal estimate for the application of `RationalWeightStatement`
to the decay problem in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, volume I, V.1.2, pp. 470–471, estimate (2). The scale
adds under composition, and the chamber count bounds the number of steps
needed from the base.
