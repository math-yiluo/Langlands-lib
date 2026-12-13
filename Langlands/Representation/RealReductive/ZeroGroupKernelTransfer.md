# Kernel differentiation on the zero group

This internal smoothing argument supplies the derivative estimates in the
constant-term method of Harish-Chandra, *Harmonic analysis on real reductive
groups I* (1975), §16, Lemma 1, printed pp. 144–145. It uses the ambient kernel
derivative of `ZeroGroupLeftSmoothing`.

Write $j:{}^0G\to A$ for the ambient algebra realization. `IsZeroKernel` asks
that $\psi:A\to\mathbb R$ be smooth and $j^{-1}(\operatorname{tsupp}\psi)$
compact. For continuous complex $f$ and a left Haar measure, define

$$
T_\psi f(g)=\int_{{}^0G}\psi(j(y))f(gy)\,dy.
$$

In $T_\psi f(g\exp(tX))$ change variables by left multiplication with
$\exp(tX)$. Differentiation at zero gives $T_{\psi_X} f(g)$, where
$\psi_X(a)=d\psi_a(-Xa)$. For $|t|\le 1$ the derivatives of the integrand
are supported on the compact product of the exponential segment and the
restricted kernel support. Joint continuity bounds them there, justifying
differentiation under the integral. The kernel derivative is smooth with
support contained in the original support.

For inner type and `RapidXiDecay d f`, the compact translate estimate bounds
$|f(gy)|$ uniformly for $y$ in the kernel support. Integrating against the
absolute kernel gives the same order of decay for the average. Induction on
its complex linear span gives both decay and closure under right differentiation
for `zeroAverageSpan`.
