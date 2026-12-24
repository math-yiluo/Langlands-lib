# The pinned split Jacquet cell and Weyl quotient measure

The integral convention is that of AGIKMS v3, §1.7, pp. 24–25 and §2.7, Proposition 2.7.3, pp. 58–59. This module constructs the two Jacquet charts and the Weyl measure for the split step of the archimedean calculation in §2.6, pp. 52–53.

Let $q:F\to N$ be the homeomorphism onto the full nilradical in `SplitRadical`. The upper root relation makes $q$ additive into the multiplicative group $N$. The function `character` sends $q(x)$ to the unit with complex value $\psi(x)$. It is continuous in complex values, unitary and nontrivial.

Write $w_0$ for the image of the pinned split Weyl matrix. In `cell`, the long element is $w_0$, the opposite group is $w_0^{-1}Nw_0$ and the integration domain is $N$ with the pushforward of the additive Haar measure. Thus the argument of the smooth section at $q(x)$ is $q(x)^{-1}w_0$ and the inverse character gives $\psi(-x)$. This proves `splitCell`. The definition makes no identification of the conjugate subgroup with an independently specified opposite radical.

`quotient` projects the same upper root into the right coset space used by the Weyl integral. `quotientMeasure` is its pushforward of the additive Haar measure. When the lift has representative $w_0$, `splitRoot` records this measure preserving map together with the lift identity.

For a Weyl lift from $P$ to $P$, `coefficient` gives
$$
\gamma\,\Omega'_{w\nu}(J f)=\Omega_\nu(f).
$$
Here $J$ must realize the integral with `quotientMeasure` and the two entire Jacquet families must use `cell` and `character` with the same inducing coordinate. The proof applies `SplitRoot.coefficient` with `splitCell` on each side, the positive direction from `SplitIwasawa` and the weight computed from `SplitRadical`. It requires the norm-one action, the radial formula, the dimension and exponent identifications, and the scalar split formula. The scalar formula holds in the real and complex strips of `SplitFormula.real` and `SplitFormula.complex`.
