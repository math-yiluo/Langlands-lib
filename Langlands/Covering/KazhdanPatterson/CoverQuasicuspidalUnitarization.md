# Real unitarization and admissibility on the full cover

Let \(F\) be a nonarchimedean local field, \(r>0\), and \(n\) nonzero
in \(F\). Use a central cocycle cover of \(\mathrm{GL}_r(F)\) by
\(\mu_n(F)\), equipped with the topology from a supplied local splitting.

The normalized determinant order takes the value \(rn\) at the \(n\)-th
power of any lift of a uniformizer scalar in rank \(r\). This lift power
is central because the commutators of a scalar lift belong to the central
kernel killed by \(n\). The determinant-unit subgroup together with the
center thus generates a subgroup of finite index. The kernel of the order
on the center is compact. Its projection lands among the scalar matrices
of absolute value one, and the cover projection is proper.

For a central character \(\chi\) and a central element \(z\) of nonzero
order, `kpCentralUnitarizingExponent` is the exponent of the real
determinant twist that makes the action at \(z\) have modulus one.
The twisted central modulus is a positive character with open kernel, so
it is trivial on the compact kernel of the order. The unitarization
argument chooses the element \(z\) supplied by
`exists_center_kpDeterminantOrder_eq`. It is the \(n\)-th power of a
uniformizer scalar lift and has determinant order \(rn\). The \(rn\)-th
power of every central element then differs from a power of \(z\) by a
member of the compact kernel. This makes the twisted central character
unitary on the entire center.

For an irreducible smooth complex representation satisfying
`IsKPQuasicuspidal` on this cover, the restriction to the determinant-unit
subgroup has compact smooth-dual coefficients. The center acts by scalars
and generates a finite-index subgroup together with this normal subgroup.
Clifford's theorem writes the restriction as a finite
direct sum of irreducibles. Each summand is admissible by compactness of
its coefficients. Projection to these summands embeds the fixed space for
an open subgroup of the cover into the direct sum of the fixed spaces for
its intersection with the determinant-unit subgroup. This proves `isAdmissible_of_isKPQuasicuspidal_via_compactCoefficients`.

For genuine irreducible quasicuspidal smooth data on the same cover, the
real twist is trivial on the determinant-unit subgroup. The compact support
of coefficients there and the finite index give compact support of the
twisted coefficient norms on the central quotient. Integrating a
product of coefficients over this quotient against inverse Haar measure
gives the invariant positive form. Irreducibility and a nonzero smooth dual
functional give definiteness. [Coefficient compactness on the full cover](CoverQuasicuspidalCoefficients.md)
