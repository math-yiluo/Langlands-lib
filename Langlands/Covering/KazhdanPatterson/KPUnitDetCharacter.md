# Characters at determinant norm one

For a positive rank $n$, `KPUnitDetTest` consists of functions on the
infinite determinant norm one subgroup whose constant extension along the
positive split centre satisfies `IsKPSplitKernel`. The map `ofKernel`
restricts a split average to this subgroup. It has a section `lift` using
a fixed normalized bump in the height variable. Two kernels give the same
test exactly when their split averages coincide.

`KPUnitDetRep` packages an irreducible unitary representation $P$ on a
complex Hilbert space. Composition with `kpArchNormalize` gives an
irreducible unitary representation of the full group. Restriction recovers
the original action, so unitary equivalence can be checked in either group.

For a full Haar measure $m$, `test` integrates the lifted kernel in this
extended representation. `test_apply` identifies the resulting operator
on a vector $w$ with

$$
\int_{\ker |\det|} f(u)P(u)w\,d\eta(u),
$$

where $\eta$ is `kpArchUnitDetHaar` for $m$. This uses the split Fourier
formula at frequency zero. The archimedean trace-class theorem applies to
the compact lift, giving a trace-class operator. Its trace defines
`character`. For a test obtained by `ofKernel` the operator is exactly the
one integrated against the original full kernel by equality of averages.

`KPUnitDetRep.separate` considers a family $Q_i$ with scalars $c_i$ whose
weighted characters sum unconditionally to $a$ times the character of $P$
on each norm one test. Applying full archimedean character separation to
the extended representations on tests of the form `ofKernel` shows that
the sum of $c_i$ over $Q_i$ equivalent to $P$ is $a$. If $a\ne 0$ such
an index exists. The empty family case proves nonvanishing of each
individual character distribution.
