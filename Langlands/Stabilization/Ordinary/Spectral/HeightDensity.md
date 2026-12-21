# A Fourier density for proper Levi terms

Arthur, *A stable trace formula III. Proof of the main theorems*, §4,
Lemma 4.3 and its proof, pp. 54–56 and 58–60, uses a height expansion
to exhibit a density independent of the multiplier. This module proves
the Fourier identity behind that step.

Use a finite dimensional real inner product space $V$ with its volume
measure for the height subspace and self-dual coordinates
$\lambda(X)=2\pi i\langle X,\xi\rangle$ on its dual. In the notation of
p. 55, the restriction $\beta(\xi)=\widehat\alpha(\nu+\lambda)$ gives
$\alpha_M(\pi;Y)=\mathcal F\beta(Y)$ with the negative sign in the
exponent. Here we take any Schwartz function $\beta$ on $V$.

For a finite set $s$ of indices with complex weights $a_i$ and Schwartz
height functions $f_i$, `heightDensity` is the inverse Fourier transform
of their weighted sum. `heightDensity_apply` gives the formula
$$
D(\xi)=\int_V e^{2\pi i\langle X,\xi\rangle}
                  \sum_{i\in s} a_i f_i(X)\,dX .
$$
The density is Schwartz. For every $\beta$, `integral_heightDensity` gives
$$
\sum_{i\in s}a_i\int_V f_i(-Y)\mathcal F\beta(Y)\,dY
 =\int_V D(\xi)\beta(\xi)\,d\xi .
$$
This pairing is bilinear. Move the inverse transform onto $\beta$ by
`SchwartzMap.integral_fourierInv_mul_eq`, then distribute the integral
over the finite sum. Each product is integrable by the Schwartz pairing
for multiplication. Negating the integration variable converts the
inverse transform of $\beta$ to the forward transform.

`exists_heightDensity` only needs Schwartz representatives on $s$.
`exists_heightDensity_of_lattice` constructs them when the height
functions have the form
$$
F_i(X)=\sum_{j\in t}\sum_{z\in L_j} c_{ij}(z)\,g_{ij}(uX-P_j z).
$$
Here $t$ is finite, $L_j$ is a discrete integer submodule of a finite
dimensional real normed space $E$, $P_j$ is a continuous linear
endomorphism of $E$, and $u:V\to E$ is a linear isometry. For each
$i\in s$ and each $j$ the coefficients satisfy `Rapid`, and the
$g_{ij}$ are Schwartz functions on $E$. Apply `Rapid.smooth` to each
inner series, sum the resulting Schwartz functions, then restrict
along $u$. Identifying a particular spectral term with the height
expansion and proving decay of its local coefficients are separate
mathematical inputs.
