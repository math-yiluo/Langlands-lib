# Fixed central character tests in the compact source quotient

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 27–29, describes the parabolic and full unipotent restrictions on
tests transforming by the inverse central character. This module gives
a compact source model of those tests on a chosen section of the
central heights.

`sectionTest` cuts a test in `SourceCentre.compactTests` to that section
and extends by zero. Local constancy follows from bi-invariance after
cutting by a function of the height. Compactness follows from
`compact_section`, since the closed support of the original test lies
in the central saturation of a compact set. `sectionClass` passes this
linear construction to the compact orbital quotient.

For ordinary or stable rows, `section_row` identifies the value at a
point of the section with the original central orbital value, and the
value elsewhere with zero. Each height has a translate on the section.
The central transformation law with its nonzero scalar therefore gives
`section_kernel`. In particular, the compact class belongs to the stable
kernel precisely when all the stable orbital values of the original
test vanish.

Near a semisimple parameter of selected height the height is constant.
`section_germ` thus gives equality on nearby ordinary regular points.
The annihilator description of the geometric fibre gives `section_fibre`
for every distribution there. If the translated unipotent bases are
indexed by centres of the height chart and those centres have selected
heights, `section_zero` identifies the parabolic kernel with vanishing
of the original height evaluations on the parabolic labels. Under the
same hypotheses `section_doubleZero` identifies the full kernel with
vanishing of the original regular germs at all these centres.
The use of the compact representative in these assertions is restricted
to the indicated section and kernel tests.
