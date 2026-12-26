# The Fourier ratio and the sign of the change of splitting

`Langlands.Endoscopy.Tempered.OrdinaryKostantFourierStatement` gives the
normalization in the language of the two Lie kernels, for the scalar
comparison in AGIKMS, arXiv:2410.13504v3, Appendix D.3–D.4, pp. 185–189.

Let $P,Q$ be kernels for the two groups over the same nonarchimedean
local field of characteristic zero with the same unitary additive
character. Use continuous additive equivalences identifying the diagonals
of their pairings with the diagonals of the forms in `WeilData`. Assume
the two Kottwitz identities in those data. For an ordinary row assume
its distinguished source coefficient $\delta$ is the Whittaker ratio
$\Delta_w/\Delta_{\rm opp}$ from the same data. This last input is the
form of the conclusion of `OrdinaryKostantFactorStatement` at the chosen
index, without the Lie discriminant.

Write $\epsilon$ for the ratio of the two torus epsilon factors and
$e\in\{1,-1\}$ for the change of splitting sign. The kernel ratio
$\gamma_P/\gamma_Q$ equals the Fourier transfer factor of the model
forms. Moreover $\delta=\epsilon e$ and
$(\gamma_P/\gamma_Q)\delta=1$. Thus the ratio is $\delta^{-1}$, and it
is $\epsilon^{-1}$ if and only if $e=1$.
