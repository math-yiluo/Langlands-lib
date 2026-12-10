# Quotient masses along a group homomorphism

The map `leftQuotientDescendHom` descends a homomorphism to left cosets of a
subgroup it annihilates. For the mass comparison, let \(f:G\to D\) be a
continuous homomorphism between second-countable locally compact Hausdorff
groups, and let \(\Delta\) be a closed subgroup of \(D\). Put
\(H=f^{-1}(\Delta)\), \(K=\ker f\), and let \(K_0\) be the copy of \(K\)
in \(H\). The descended maps are \(q_K:K\backslash G\to D\) and
\(q_{K_0}:K_0\backslash H\to\Delta\).

Use the Borel measurable structures on the groups, subgroups, and quotient
spaces. The measures \(\mu_G,\mu_D,\mu_H,\mu_K,\mu_{K_0},\mu_\Delta\)
are finite on compact sets. The four subgroup measures are right invariant,
and \(\mu_K,\mu_\Delta\) are positive on nonempty open sets. The
identification \(K_0\cong K\) pushes \(\mu_{K_0}\) forward to \(\mu_K\).
Each quotient measure satisfies `IsCompatible` for the indicated pair
of measures. It is nonzero and regular, every right translation preserves
it, and the Weil formula includes integrability of the averages of
compactly supported continuous test functions.

| Quotient | Measure | Ambient and subgroup measures |
| --- | --- | --- |
| \(K\backslash G\) | \(\nu_K\) | \((\mu_G,\mu_K)\) |
| \(K_0\backslash H\) | \(\nu_{K_0}\) | \((\mu_H,\mu_{K_0})\) |
| \(H\backslash G\) | \(\nu_H\) | \((\mu_G,\mu_H)\) |
| \(\Delta\backslash D\) | \(\nu_\Delta\) | \((\mu_D,\mu_\Delta)\) |

If \((q_K)_*\nu_K=\mu_D\) and \((q_{K_0})_*\nu_{K_0}=\mu_\Delta\),
then `IsCompatible.measure_univ_comap_eq_of_kernel` proves that \(\nu_H\)
and \(\nu_\Delta\) have equal total mass.

The proof uses the product of a normalizing function for \(K\) on \(G\)
and the pullback of a normalizing function for \(\Delta\) on \(D\).
Integration in stages over \(K_0\backslash H\) shows that the product
normalizes \(H\) on \(G\). Integrating it over \(G\) in stages through
\(K\backslash G\) gives the mass of \(\Delta\backslash D\), including the
case of infinite mass.
