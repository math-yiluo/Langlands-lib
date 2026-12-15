# Plancherel along a real height

For a continuous family $f_x$ of complex test functions on a group $G$,
`kpHeightFourier` is the integral of $f_x(g)e^{-2\pi i s H(g)}$ against
left Haar measure. Here $x$ belongs to a compact first countable Hausdorff
parameter space $X$ with finite Borel measure. The group is locally compact
and second countable with Borel structure and s-finite Haar measure.

Suppose the family is jointly continuous with supports in one compact set,
and that a continuous family $a(u)$ translates the continuous height $H$
by $u$ under left multiplication. Then `kpHeightFourier_plancherel` proves
square integrability on $X\times\mathbb R$. Its squared norm equals the
integral of $|D_x(t)|^2$ on the same product, where $D_x$ is the density
`kpHeightDensity` of $f_x$.

The proof uses `integral_kpHeightDensity_mul` with the Fourier character.
Each density is continuous with compact support and the densities have a
common compact support bound. `Langlands.Analysis.ae_fourier_toLp_eq`
identifies the Fourier integral with the unitary Fourier transform almost
everywhere. Preservation of the inner product gives equality of the two
squared norms on each real line. Joint measurability follows by integration,
and the joint continuity and compact support of the densities permit
integration over the parameter. This derivation allows application to
families indexed by a maximal compact subgroup without decay hypotheses.
