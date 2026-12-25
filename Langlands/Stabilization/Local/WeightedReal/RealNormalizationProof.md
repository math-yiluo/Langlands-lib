# Comparing regular orbital normalizations

`realNormalizationComparison` proves `RealNormalizationStatement` under
the archimedean orbital hypothesis in the statement. This is a comparison
of the invariant quotient in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1 (2016), I.2.4, p. 34, and the support
convention used in V.1.3, pp. 474–475, with their realizations in
`GeometricTransfer.ArchIntegrals`.

Write \(A\) for the quotient defined using full stabilizers and \(B\)
for the normalized one. On a common compact test \(f\), the definitions
give \(B_p(f)=c_p A_p(f)\), where \(c_p\) is the square root of the
absolute moving determinant times the index of the neutral stabilizer.
`realNormalization_ne_zero` uses `movingDet_ne_zero` for the semisimple
model at \(p\). Taking the norm, raising it to the prescribed power and
taking the real square root preserves positivity. The other factor is
nonzero by `ArchIntegrals.index_ne_zero`.

Consequently each equation \(B_p(f)=0\) is equivalent to \(A_p(f)=0\).
`kernel_rescale` intersects these kernels, and `Submodule.quotEquivOfEq`
gives the linear equivalence \(e\) induced by the identity. Every class
has a test representative, so the same scaling formula holds for
evaluations after pullback by \(e\). For any subset of the regular
indices, `span_rescale` proves the two inclusions of spans in the
continuous dual of \(A\). Multiplying a continuous generator by \(c_p\)
or \(c_p^{-1}\) gives a continuous generator on the other side.

If continuous forms on \(A\) and \(B\) correspond under \(e\), they take
the same value at the class of every compactly supported test, because
\(e\) maps the class of a test in \(A\) to its class in \(B\). In
particular they vanish together on each test whose support misses a
given set. Thus the support predicates agree for every set, in
particular for a finite union of orbits. `orbit_eq` identifies the orbit with conjugacy
under the whole rational group. `realClassFibre_eq_overSemisimple`
reorders the witnesses for a commuting unipotent factor over a
semisimple conjugate. Combining these identifications gives the last
equivalence for geometric distributions over a class. The proof uses
the two given topologies separately and asserts no bicontinuity of \(e\).
