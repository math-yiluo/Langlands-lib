# Standard character data for local orbit isolation

`HeckeLocalRowsStatement` relates two descriptions of the local expansion
in Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 154–160, especially (3.5.3)–(3.5.8). It supplies hypotheses of
`HeckeLocalStatement` separately so that interpolation on Levi tests
can also be used with a supplementary character sum.

## Interpolation

For each Levi and finite list of distinct orbits, `StandardModels`
requires a `StandardTraces` realization of the indicated reference
traces after averaging. The ordinary test space and the finite list of
standard modules can depend on the list of orbits. With
`StandardTraceInterpolationStatement` and its finite rank separation
and local trace interpolation premises, this gives `R.Interpolates`.
The passage from Levi tests to compatible families of bounded type
remains the separate `Sections` input of `HeckeLocal`.

## Transition coefficients and orbits

`Presentation` matches the Levi and orbit labels of the rows \(R\)
in `HeckeLocal` with the orbit labels of the standard character data
\(M\) in `OrbitProducts`. The second bijection matches occurrences,
remembering both a standard module and a lifted triple. It respects
the finite term lists, the leading terms, and the associated orbit.
The presentation preserves exponent norms, Levi dimensions and
positive multiplicities. On the term list of \(l\) it requires the
coefficient of each occurrence \(b\) to be the product of the integral
inverse transition coefficient and the Fourier pairing in \(M\).

With `OrbitProductsStatement`, the local triangularity condition follows
for \(R\), and leading labels and full orbit entries agree under the
orbit bijection. `FiniteClasses` asks for finite fibres of a class map
constant between a nonzero occurrence and the leading orbit of its
character. This yields the finite closure property `R.FiniteBlocks`.
`Formula` is the character identity in standard module and triple
coordinates for arbitrary tuples of tests. Restricting it to compatible
families gives `R.Expands`. The standard character data, finite classes
and character identity are inputs from local representation theory.
