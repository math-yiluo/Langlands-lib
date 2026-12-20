# Integrated fibre action on a compact coordinate set

`compactFibreIntegral` constructs the bounded linear map on continuous
scalar tests used in `SchwartzModelKernel.kernel`. Let $i:Y\to V$ be
measurable, $L\subset V$ compact in a Hausdorff space with its Borel
measurable structure, and $\eta(i^{-1}L)$ finite. For a family $\sigma_y$
of complex linear isometries on a Banach space $F$ with almost everywhere
strongly measurable orbits, the map sends $f\in C(L,\mathbb C)$ to

$$w\longmapsto\int_Y \widetilde f(i(y))\,\sigma_y w\,d\eta(y),$$

where $\widetilde f$ is extension by zero. The coordinate map need not be
injective, so the integration can include variables on which the action
is trivial.

The proof uses measurability of the subtype embedding to make the extension
measurable. The norm of the integrand is bounded by the indicator of
$i^{-1}L$ times $\|f\|_\infty\|w\|$. This proves integrability, justifies
linearity in both arguments and gives the operator norm bound
`compactFibreIntegral_norm_le` by $\eta(i^{-1}L)$.
`compactFibreIntegral_apply` removes the extension when $f$ is the restriction
of a continuous test already vanishing off $L$. Hilbert–Schmidt smoothing
for such tests is a separate property of the fibre action.
