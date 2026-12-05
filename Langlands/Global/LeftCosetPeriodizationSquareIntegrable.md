# A square-integral estimate for periodization

Let \(\Lambda\leq\Gamma\) be subgroups of a second countable topological group
\(H\), with \(\Gamma\) discrete. Both left quotient measures come from the
same left invariant measure on \(H\).
`lintegral_nonnegativePeriodization_eq` unfolds the lower integral on
\(\Gamma\backslash H\) of the nonnegative periodization of a measurable
left \(\Lambda\)-invariant function to its lower integral on
\(\Lambda\backslash H\).

Let \(f:H\to\mathbf C\) be measurable and left \(\Lambda\)-invariant and
vanish outside a measurable left \(\Lambda\)-invariant set \(B\).
Write \(N_B(x)=\sum_{c\in\Lambda\backslash\Gamma}1_B(\rho_c x)\), with
\(\rho_c\) the chosen coset representatives. If \(N_B\) is finite
everywhere, `periodizationSquareIntegralBound` proves

\[
\int_{\Gamma\backslash H}
 \left(\sum_{c\in\Lambda\backslash\Gamma}|f(\rho_c x)|\right)^2\,dx
\;\leq\;
\int_{\Lambda\backslash H}N_B(x)|f(x)|^2\,dx .
\]

Both sides are lower integrals and may take the value \(+\infty\).

## Proof

The unfolding follows from the disjoint translates of a Borel
fundamental domain, as in `EisensteinConstantTerm.lintegral_unfold`. Use
left invariance of the measure on each translate and sum the lower
integrals. This extends the unfolding calculation to functions with
values in the extended nonnegative reals.

Right multiplication permutes the cosets and makes \(N_B\) left
\(\Gamma\)-invariant by `EisensteinConstantTerm.tsum_out_mul_left`.
Finiteness of \(N_B(x)\) gives a finite set of cosets with \(\rho_c x\in B\).
Apply the finite Cauchy–Schwarz inequality to the sum of the norms over
that set. The resulting bound is the nonnegative periodization of
\(N_B|f|^2\), so the lower-integral unfolding gives the stated estimate.
