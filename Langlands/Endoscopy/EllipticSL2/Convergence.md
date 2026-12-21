# Convergence on the elliptic centralizer quotients

Let $F$ be a normed field which is a proper metric space, $d$ a nonsquare,
$z=a+b\eta$ of norm one with $\eta^2=d$ and $b\ne 0$, and $u\in F^\times$.
In `Langlands.Endoscopy.EllipticSL2`, for either [representative](Orbital.md)
$\delta_i$ write $C_i$ for its centralizer in $G=\mathrm{SL}_2(F)$.
The map `quotientOrbit` sends $C_i x$ to $x^{-1}\delta_i x$.

`pairIntegrable_of_compactSupport` proves absolute integrability of both
orbital integrands $C_i x\mapsto f(x^{-1}\delta_i x)$ for continuous,
compactly supported $f:G\to\mathbb C$ and any pair of Borel measures
finite on compact sets. In particular `CompatibleOrbits.pairIntegrable`
applies this to the regular measures in `CompatibleOrbits`. These results
supply the analytic justification for integrating such tests in the
elliptic formula of T. Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, pp. 58–59, (2.5.1) (`singapore-endoscopy-beyond-2024`,
PDF pp. 71–72, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Indeed $C_i$ is compact as the fibre over $\delta_i$ of the [proper map
on the group](ProperOrbit.md). The group is locally compact by its closed
matrix embedding, so the left quotient is locally compact Hausdorff.
`quotientOrbit_continuous` uses the quotient topology. For a compact set
in $G$, its preimage in the quotient is the continuous image of its
compact preimage in the group. This proves `quotientOrbit_proper`.
The integrand is continuous and supported in the compact preimage of the
topological support of $f$, giving the required integrability.
