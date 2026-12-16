# Selection on the determinant unit subgroup

The declarations are in `Langlands.TraceFormula.DiscreteSeriesSelection`. They use
representations on complex vector spaces in `Type` and a finite completion of a
number field. Write $G=\mathrm{GL}_{r+1}(K_v)$, $d=r+1$ and $G^1=\ker|\det|$.

`IsKPSelectionTest v r ρ φ` imposes three conditions on a Schwartz–Bruhat test.

* The test vanishes outside $G^1$.
* For every Haar measure, any irreducible admissible unitarizable generic
  representation with nonzero distribution on the test is equivalent to $ρ$
  twisted by an unramified unitary character of the determinant.
* On all regular elliptic elements sufficiently close to the identity the orbital
  integral is nonzero, for every Haar measure on $G$, every right invariant Haar
  measure on the centralizer and every compatible quotient measure.

`KPSelectionSliceStatement`, proved by `kpSelectionSlice`, gives such a test from a
Schwartz–Bruhat function $f$ normalized on determinant slices for a unitary central
character $χ$. For a fixed Haar measure suppose that at central character $χ$
nonzero distribution on $f$ forces an irreducible admissible generic representation
to be equivalent to $ρ$. Assume also orbital nonvanishing as above for that Haar
measure. If $f$ has vanishing constant terms, the output does too.

## Proof

This is an internal variant of the Fourier argument in
`GeneralLinearDiscreteSeriesSelectionTestReduction`. We separate the fixed central
character selection hypothesis from the cutoff and keep the entire neighborhood
condition for use with `kpRegularRationalOrbit`.

Restrict $f$ to $G^1$, extending by zero, to get $φ$. If the distribution of $π$
on $φ$ is nonzero, covariance gives agreement between its unitary central character
$ω$ and $χ$ on central elements of degree zero. Choose a scalar $s$ of determinant
degree $d$ and a $d$-th root $c$ of $χ(s)/ω(s)$. For a primitive $d$-th root of unity
$ζ$, use the $d$ unitary weights $(ζ^k c)^{\deg\det g}$ with $0\le k<d$. Their sum
vanishes unless the degree is divisible by $d$. In the divisible case normalization
forces degree zero wherever $f$ is nonzero. Thus summing the weighted tests gives
$dφ$. Some corresponding twist of $π$ has nonzero distribution on $f$. It is
still generic, and has central character $χ$ by the calculation on $s$ and on
degree zero. Change of Haar measure preserves nonvanishing. Apply the selection
hypothesis and undo the twist.

The determinant cutoff is constant along each translated unipotent radical. The
integrand there either remains unchanged or vanishes identically, preserving both
integrability and the zero integral. On the intersection of the given neighborhood
with the open subgroup $G^1$, the cutoff is one on entire conjugacy classes.
Rescaling the orbital quotient measure by the inverse Haar ratio proves the
assertion for arbitrary Haar measures.

`kpDiscreteSeriesSelection` applies this result to an irreducible admissible
square-integrable $ρ$. The normalized pseudo-coefficient comes from
`BaseChange.determinantSlicePseudoCoefficientExistence` and the fixed character
selection follows from `nonempty_equiv_of_distribution_ne_zero`.
