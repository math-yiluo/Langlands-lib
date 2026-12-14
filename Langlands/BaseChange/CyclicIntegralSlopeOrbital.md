# Full order slices at integral slope

`cyclicIntegralSlopeOrbital` concerns an unramified Galois extension $E/F$ of $p$-adic
fields of degree $d=m+1$ and a continuous circle character $\kappa$ of $F^\times$
whose kernel is the norm subgroup. Write $q$ for the residue cardinality of $F$.
Take a regular semisimple $\gamma\in\mathrm{GL}_d(F)$ of integral slope $k\ge 0$ in
the sense of `compactSlopeSet` with scaling unit $c$ of order $-k$ and denominator one.
For $a$ of order $kd$ the $\kappa\circ\det$ weighted orbital integral of the full order
slice test at $a$ equals

$$
 (-1)^{(d-1)k} q^{(d-1)dk/2}
$$

times that of the full rotation test of exponent $kd$. The full block gives the maximal
order, and the rotation coset is $\pi^k\mathrm{GL}_d(\mathcal O_F)$ by
`cyclicFullShape_J0` and `cyclicFullShape_rotation`. The equality holds for every
regular right-invariant quotient measure, including zero. The definition of
`kappaOrbitalIntegral` assigns zero on both sides if the weight is nontrivial on the
centralizer. No bound on $d$ in terms of $p$ enters this identity.

The proof uses `cyclicCompactGermAtRank` with twisting degree $d$ and partition size one
for the expansion at $\gamma$. The second expansion and both ordinary reference values
come from `cyclicRankOneSliceReference` over $E$. The residue cardinality of $E$ is
$q^d$ and `kappa_eq_one_iff_dvd_order` gives the character criterion, so
`cyclicFullOrderSlice` applies with both group measures normalized on the standard
maximal compact subgroups.

For the extension to arbitrary quotient measures, the regular semisimple centralizer is
closed and commutative. Its Haar measure is right invariant and admits a quotient measure
compatible with the normalized group measure. Every nonzero regular right-invariant
quotient measure is a positive scalar multiple of this one by
`exists_pos_smul_eq_of_rightInvariant_quotient`. Both orbital integrals scale by that
same scalar.
