# Quotient masses in stages over a discrete subgroup of the target

Let \(f:G\to D\) be a continuous homomorphism, let \(\Delta\subseteq D\)
and \(\Gamma\subseteq G\) be discrete subgroups, and set
\(K=\ker f\), \(H=f^{-1}(\Delta)\). Write \(\Gamma_K=\Gamma\cap K\)
as a subgroup of \(K\), \(\Gamma_H=\Gamma\cap H\) as a subgroup of \(H\),
and \(K_0\) for the copy of \(K\) inside \(H\). The definition
`kernelPreimageMeasure` is `Measure.comap` of \(\mu_K\) along the
canonical topological group isomorphism \(K_0\cong K\).
With Borel structures on both carriers, this transports \(\mu_K\)
to \(K_0\) and preserves right invariance, finiteness on compact sets,
and positivity on nonempty open sets.

For `IsCompatible.measure_univ_count_kernel_of_lifts`, \(G\) is a
second-countable locally compact Hausdorff group, \(D\) is a Hausdorff
space with a group structure, and \(\Delta\) is closed. Assume each
\(f(y)\) with \(y\in H\) equals \(f(z)\) for some \(z\in\Gamma\).
Use Borel structures on \(K,H,\Gamma_K,\Gamma_H\) and their quotient
spaces. Let \(\mu_K,\mu_H\) be finite on compact sets, with \(\mu_K\)
the restriction pullback of \(\mu_H\) under the open inclusion \(K\to H\).
Then the compatible counting-normalized measures \(\nu_{\Gamma_K}\)
on \(\Gamma_K\backslash K\) and \(\nu_{\Gamma_H}\) on
\(\Gamma_H\backslash H\) have equal total mass. Indeed \(K\) meets
every left \(\Gamma_H\)-coset in \(H\). `OpenHomQuotientHaar` transports
the compatible measure along the resulting quotient homeomorphism.

For `IsCompatible.measure_univ_count_fibration`, both \(G\) and \(D\)
are second-countable locally compact Hausdorff groups and
\(f(\Gamma)=\Delta\). Use Borel structures on all group and quotient
carriers. The measures \(\mu_G,\mu_D,\mu_K,\mu_H\) are finite on compact
sets, \(\mu_K,\mu_H\) are right invariant, and \(\mu_K\) is positive on
nonempty open sets. Use the same restriction identity for \(\mu_K\).
Use compatible quotient measures, which are nonzero, regular, and invariant
under right translation and satisfy the Weil formula for the indicated
ambient and subgroup measures. Here \(\mu_{K_0}\) is `kernelPreimageMeasure`
applied to \(\mu_K\).

| Quotient | Measure | Ambient and subgroup measures |
| --- | --- | --- |
| \(\Gamma\backslash G\) | \(\nu_\Gamma\) | \(\mu_G\) and counting on \(\Gamma\) |
| \(\Delta\backslash D\) | \(\nu_\Delta\) | \(\mu_D\) and counting on \(\Delta\) |
| \(\Gamma_K\backslash K\) | \(\nu_{\Gamma_K}\) | \(\mu_K\) and counting on \(\Gamma_K\) |
| \(\Gamma_H\backslash H\) | \(\nu_{\Gamma_H}\) | \(\mu_H\) and counting on \(\Gamma_H\) |
| \(K\backslash G\) | \(\nu_K\) | \((\mu_G,\mu_K)\) |
| \(K_0\backslash H\) | \(\nu_{K_0}\) | \((\mu_H,\mu_{K_0})\) |
| \(H\backslash G\) | \(\nu_H\) | \((\mu_G,\mu_H)\) |

Assume the map induced by \(f\) pushes \(\nu_K\) forward to \(\mu_D\).
Then the theorem gives
\[
\nu_\Gamma(\Gamma\backslash G)
=\nu_{\Gamma_K}(\Gamma_K\backslash K)\,\nu_\Delta(\Delta\backslash D)
\]
in the extended nonnegative reals.

`QuotientHaarInStages` factors the mass into the masses of
\(\Gamma_H\backslash H\) and \(H\backslash G\). The kernel inclusion
identifies the first mass with that of \(\Gamma_K\backslash K\).
The map on \(K_0\backslash H\) pushes the Weil measure forward to
counting measure on \(\Delta\) by `OpenKernelQuotientCount`, since
\(\mu_{K_0}\) is the restriction pullback of \(\mu_H\). With the
pushforward to \(\mu_D\) this gives the second mass as that of
\(\Delta\backslash D\) by `OpenHomQuotientFibration`.
