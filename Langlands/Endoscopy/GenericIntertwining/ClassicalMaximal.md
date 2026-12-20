# The two factors of a classical maximal step

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Lemma 2.2.2 and its proof on pp. 40–41,
decompose the calculation for $\mathrm{GL}_k(E)\times G_0$. This module
proves the scalar part after identifying the Shahidi factors with the
indicated Artin factors.

`GradedFactor` records the direct and dual $L$-factors and the direct epsilon
factor. `gamma` and `inverseArthur` use the dual at $1-s$ and the direct
factor at $1+s$, respectively. They use total division, with the comparison
of products made on a punctured neighborhood. `step` allows a Weyl constant
$c$ and a multiplier $u$ of the epsilon factor. Its local coefficient and
normalizer are $(u/c)\gamma$ and $(c/u)\gamma_A^{-1}$ at the chosen argument.

In `ClassicalMaximal`, `tensor` represents
$\phi_\tau\otimes\phi_{\pi_0}^\vee$ over $E$ and `second` represents
$R\circ\phi_\tau$ over $F$. The intended $R$ is the symmetric square for
odd special orthogonal groups, the exterior square for symplectic and even
orthogonal groups, and the plus or minus Asai representation for unitary
groups of even or odd dimension, respectively. The data are supplied directly.
`n₀` is the dimension of the standard parameter of the residual group.
`extension` is one in the equal-field case and the Langlands constant
$\lambda(E/F,\psi_F)$ in the quadratic case.

`coefficient` and `normalizer` put $c=\lambda(w)$ and
$u=\lambda_0=\mathrm{extension}^{k n_0}$ on the tensor term at $s=dz$.
The second term at $2s$ takes both constants equal to one. `ratio_step`
uses multiplication of the continued ratios of `SpectralStep`.
`product_limit` gives the product of the two dual-to-direct ratios at one,
even if an individual factor has a pole at zero. The construction assumes
regularity at one and a nonzero slope. It does not assert the local factor
comparison or that the given scalar acts on a particular induced model.
