# Jacquet exponents of the section-normalized elementary tests

`kpSectionCellExponents` is the multiset of joint exponents of a lattice
acting on fixed vectors of the Borel Jacquet module. This is an internal
variant of `kpCoveredCellExponents` in `KPCellLattice`. For any degree it
uses `kpTorusPowerSection` from `KPRootPowerCharacter`. At an integral
weight $w$ the tuple $a$ has entries $\varpi^{w_i}$, where $\varpi$ has
multiplicative valuation less than one. The lattice acts by the cocycle
section at $\operatorname{diag}(a^n)$, scaled by the inverse diagonal half
modulus at $a^n$. The fixed subgroup is the intersection of the lifted
cell subgroup with the covered Levi. Finite dimensionality follows by
applying the contraction criterion at the strict weight with entries $-i$.

`kpSectionCell_expansion` assumes a nonarchimedean local field, a central
cocycle with the given diagonal formula, split data whose base contains
the cell subgroup $I$, and $n$ nonzero in the field and prime to the
residue characteristic. For an admissible representation with kernel
character $\varepsilon$ and a strictly decreasing weight $w$, the character
distribution on `kpSectionCellTest` is
\[
 |\mu_n(F)|\,\mu(\widetilde I)\sum_z \prod_i z_i^{w_i},
\]
where $\widetilde I$ is the split lift and $z$ runs through the exponents
with multiplicity. The measure $\mu$ is any Haar measure on the cover.

Indeed, `kpProjectedRegularCell_trace` expresses the uncorrected trace in
terms of the action of the raw power lift. On representatives in the
Jacquet quotient that action is $\varepsilon(d(a))$ times the action of
the section, by `kpSectionCellCoefficient_mul` and the kernel character.
This equality descends to the fixed vectors (`kpSectionCell_action`).
Linearity of the distribution and the trace cancels the two character
factors. Strictness identifies the Weyl factor with the scale in the lattice
action, so `trace_eq_kpLatticeExponents` gives the displayed sum.
