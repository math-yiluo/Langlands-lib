# Scalar multipliers for the shifted radial Laplacian

The correction in `radialCutoff` can be applied to the scalar coefficient
of a pure exponential. To compute its image one needs the conjugate of the
shifted Laplacian by that exponential. For real $q$ and complex $t$,
`radialMultiplier` sends a smooth complex function $g$ to

$$
M_{q,t}g=(q-t^2)g-2tg'-g''.
$$

`image` proves

$$
(q-\partial_u^2)(g(u)e^{tu}b)=(M_{q,t}g)(u)e^{tu}b
$$

for any fixed vector $b$ in a complex inner product space. The proof
differentiates the scalar product $g(u)e^{tu}$ and then its scalar action
on $b$. It applies the first derivative formula again with $g'+tg$ in
place of $g$ and expands the scalar coefficients.

`radialMask` is the complex-valued cutoff $\operatorname{smoothTransition}(2-u)$.
`cutoff_image` specializes the calculation to this function. The multiplier
is smooth and agrees with $(q-t^2)g$ on every region where $g$ is locally
constant. In particular it equals $q-t^2$ for $u<1$ and zero for $u>2$
when $g$ is `radialMask`.
