# Simultaneous local logarithms of Cartan root characters

For a Cartan subalgebra, `eventually_exists_cartan_log` gives a logarithm of each sufficiently small element of its Cartan subgroup in any prescribed neighborhood of zero in the Cartan subalgebra. Here smallness in the group means proximity to the identity.

The ambient exponential chart supplies a small Lie algebra vector $Z$. Since its exponential fixes every Cartan vector $Y$ under the adjoint action, it commutes with $\exp(tY)$. Thus $\operatorname{Ad}(\exp(tY))Z$ and $Z$ have the same exponential. Both lie in the chart for small $t$, so they coincide. Differentiating gives $[Y,Z]=0$, and the Cartan subalgebra is self-normalizing.

For a θ-stable Cartan, let $g_n$ be any family in its Cartan subgroup indexed by a type carrying an ultrafilter. Among a fixed finite family of roots, consider those for which $\xi_\alpha(g_n)$ tends to one along the ultrafilter. `eventually_exists_cartan_root_log` shows that eventually a single vector $Y_n$ realizes the principal logarithms of all these values by $\alpha(Y_n)$.

Indeed, `exists_cartanSubgroupPolar` gives $g_n=k_n\exp X_n$ with $k_n$ compact and $\alpha(X_n)$ real. The compact factors converge along the ultrafilter to some $k_0$. Since the root characters on the compact part have modulus one, $\exp(\alpha(X_n))=|\xi_\alpha(g_n)|$. Consequently $\xi_\alpha(k_0)=1$ for each of the selected roots. Apply the local logarithm result to $k_0^{-1}k_n$, obtaining $Z_n$ with all root imaginary parts strictly between $-\pi$ and $\pi$. The exponential formula for root characters and `Complex.log_exp` then give the claim with $Y_n=Z_n+X_n$.
