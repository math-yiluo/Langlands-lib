# One kernel indicator and a joint sample of section differences

This is a finite-dimensional reduction of the [comparison of sections](ProperSections.md)
for the normalized self-intertwining distributions in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3, §1.10, pp. 29–31](https://arxiv.org/abs/2410.13504v3).

Fix two presentations $p,q$ of the same key. Take any [common spanning
level](ProperLevel.md) $C$ for their operators, with its two coset bases.
`ProperLevel.Sample` indexes their union. For a coset on side $e$,
`difference` is a vector indexed by the full component quotient. Its
coordinate at $b$ subtracts the section value of $q$ from that of $p$.
In the full even orthogonal case set the coordinate to zero unless $e$
is the determinant of the section lift for $q$ at $b$.

`Selection` specifies a spanning list of these difference vectors, indexed
by **at most the order of the full quotient** many cosets in total.
`select_samples` extracts a linearly independent subfamily and applies
the dimension bound for the space of functions on the finite quotient.
The list can be empty when all differences vanish. The bound concerns
cosets after selection. Establishing the spanning condition may require
knowing the full evaluation matrix, and the level and list may depend on
the operators and both presentations.

Under the action laws for $q$, `Selection.checks_iff` proves that
`C.Tests` is equivalent to the following two checks.

* Evaluate the [kernel defect](ProperKernelCosets.md) of $q$ on the
  mass-one indicator of the level subgroup and require zero.
* Require every selected difference vector to vanish.

The indicator detects descent, which identifies every kernel word with
the unit in the distribution. The span of the selected zero columns is
zero, giving the section comparisons on both bases. Conversely the full
basis tests give the kernel traces, hence descent, and equality on every
allowed coordinate of each selected vector.

`ProperLevel.tests_iff_descent` also identifies the full tests with
descent and agreement on all supported tests. For necessity use the
component bases. For sufficiency evaluate the agreement on the basis
cosets with the prescribed support. This removes dependence on the
chosen level. Consequently `sectionLevels_iff_checks` replaces the
existential levels in [the proper packet criterion](ProperCriterion.md)
by any given levels and spanning selections under the action laws for
all positive presentations. The quantifier over those presentations
remains in force.
