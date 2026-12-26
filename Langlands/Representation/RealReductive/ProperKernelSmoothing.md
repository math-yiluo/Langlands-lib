# Smoothing integrals over a proper map into the group

This module adapts the smoothing integrals of `InductionSmoothing` to integrals over a space
mapped into the group. There the integral runs over the group $G$ itself:
`kernelIntegral μ ι Θ f g` $=\int_G \Theta(\iota g,\iota h)\,f(h)\,d\mu(h)$. Here it runs over
a space $Z$ with a continuous map $j\colon Z\to G$ such that $j^{-1}(K)$ is compact for every
compact $K\subseteq G$. The main example is the inclusion of a closed subgroup. The
definition is

$$\texttt{properKernelIntegral}\ \mu\ \iota\ \Theta\ j\ f\ (g)
  = \int_Z \Theta\bigl(\iota(g),\iota(j z)\bigr)\, f(z)\, d\mu(z).$$

The kernel $\Theta$ satisfies `IsSmoothingKernel ι Θ`. So $\Theta$ is smooth, and
$\Theta(a,b)\neq0$ only when $ab$ lies in a closed set $S$ with compact preimage
$\iota^{-1}(S)$. The map $\iota\colon G\to A$ into a normed $\mathbb R$-algebra is continuous
and multiplicative. The function $f\colon Z\to E$ is continuous with values in a real normed
space. On $Z$ we assume a Borel, second countable, Hausdorff topology, and $\mu$ is finite on
compact sets.

## Results

- `IsSmoothingKernel.exists_bound_proper` bounds the norm of the integrand for $g$ in a
  compact set $\Gamma$ by $C$ times the indicator of the compact set
  $Y=j^{-1}\{g^{-1}h : g\in\Gamma,\ h\in\iota^{-1}(S)\}$. If $\Theta(\iota g,\iota(jz))\neq0$
  then $\iota(g\,jz)\in S$, so $z\in Y$. Continuity on $\Gamma\times Y$ gives an upper
  bound for the norm. Taking the larger of that bound and zero gives a nonnegative $C$,
  even when the product is empty.
- `IsSmoothingKernel.continuous_apply_proper` and `IsSmoothingKernel.integrable_proper`: each
  integrand is continuous, and it is integrable because it is dominated by a constant times
  the indicator of a compact set.
- `continuous_properKernelIntegral`: on a locally compact, first countable group the integral
  is continuous in $g$. The proof applies dominated convergence (`continuousAt_of_dominated`)
  with the bound for a compact neighbourhood of the point.
- `hasDerivAt_properKernelIntegral` assumes that $A$ is complete and $\gamma$ is a continuous
  one-parameter subgroup with $\iota(\gamma(t))=\exp(tx)$. Writing $I$ for the integral
  defined above, the function $t\mapsto I(g\gamma(t))$
  has derivative at $0$ equal to the integral against `kernelDerivative x Θ`. The proof
  differentiates under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
  It uses the bound for the compact set $g\gamma([-1,1])$ and the kernel `kernelDerivative x Θ`,
  which is again a smoothing kernel (`IsSmoothingKernel.derivative`).
- `isSmoothAlong_properKernelIntegral` assumes that $A$ is complete and $G$ is locally compact
  and first countable. The integral is smooth along every family of such continuous
  one-parameter subgroups in the sense of `IsSmoothAlong`. The iterated derivative along a
  word $w$ is the integral against `kernelWord x w Θ`, and the previous two results apply to
  that kernel (`IsSmoothingKernel.word`).

The proofs follow those of `IsSmoothingKernel.exists_bound`, `continuous_kernelIntegral` and
`isSmoothAlong_kernelIntegral` in `InductionSmoothing`. The only change is that the compact
set carrying the integrands is pulled back along $j$.
