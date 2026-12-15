# Lattice expansions of the regular tests

Write $a(w)_i=\varpi^{w_i}$, where $\varpi$ is nonzero and has multiplicative
valuation less than one. A strictly decreasing weight $w$ gives strictly
increasing multiplicative valuations. For the linear group use the central
Levi element $t(a)$ given by the diagonal. On the cover use the power lift,
which is multiplicative on diagonal tuples in odd degree by
`kpNthPowerLift_mul_of_odd`.

`kpCellLattice` acts on the fixed vectors of the unnormalized Jacquet module
for the intersection of the chosen subgroup with the Levi. The action at $w$
is the action of $t(a(w))$ multiplied by $\delta(a(w)^d)^{-1/2}$, where
$d=1$ for the linear group and $d=n$ for the cover. The scalar is a character
by the Levi modulus formula. The center preserves the fixed space, so these
operators define a lattice representation. Its trace is the normalized
cell trace by `kpCellLattice_trace`.

The contraction for the weight $w_i=-i$ gives finite dimension from
admissibility. Applying `kpLatticeExponents` defines `kpCellExponents` and
`kpCoveredCellExponents`. For every strict weight, `kpRegularCell_expansion`
expresses the distribution on the regular test as the mass of the subgroup
with diagonal reduction times the sum of the corresponding tuple characters
at $w$. The proof uses `kpRegularCell_trace` and `trace_eq_kpLatticeExponents`.

For the covered formula `kpProjectedRegularCell_expansion`, take $n$ odd,
nonzero in the field and prime to the residue characteristic. Assume that the
splitting domain contains the subgroup with diagonal reduction and the kernel
acts by the specified character. Apply `kpProjectedRegularCell_trace` and the
same trace expansion after checking strictness of the powered diagonal.
The prefactor is the mass of the lifted subgroup times $|\mu_n(F)|$. The
exponents already incorporate the power lift, so the character argument
remains $w$.
