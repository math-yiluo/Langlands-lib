# Proof of descent of the stable terms to Levi pair classes

`ordinaryPairClasses` proves `OrdinaryPairClassesStatement`. The two
row computations describe the summands used in James Arthur,
*A stable trace formula I. General expansions*, §10, pp. 132–135
and 139–140. The last step supplies the class values used in the
change of indices of Lemma 10.2.

## Reindexing

In `sum_image` an injection \(m\) identifies a row \(a\) with
\(b\circ m\), and \(b\) vanishes off the image. Taking images and
injective preimages gives both implications for finite support.
Restricting the sum of \(b\) to the image gives the sum of \(a\).

`sum_fibres` uses this twice with a common function on the target,
the indicator of \(t\) times \(bw\), where \(w\) sums \(v\) over
the fibres of \(m\). First use the inclusion of \(t\). Next use \(m\)
itself. Each fibre above the image is a singleton, and every other
fibre is empty. The condition that a nonzero \(b(m(i))v(i)\) forces
\(m(i)\in t\) justifies the indicator on the image.

## Stable row computations

For the trace row, the original part of the induced domain is
stable by definition. On the induced part use the restriction law
on a nonzero entry. The local vanishing on each proper datum leaves
just the identity datum with weight one.

For `level_sum` take \(m\) to be the injective product map for the
two sets of places and \(t\) the enlarged stable basis. A nonzero
product has elliptic support by `coefficientRecursion`. Its second
factor belongs to the stable classes by the indicator. Largeness
gives admissibility and smaller elliptic vanishing forces membership
in \(t\). Apply `sum_fibres` and use the resulting finite support to
sum first over the second factor. When the elliptic coefficient is
nonzero, that factor is already in the projection of the elliptic
domain. The remaining indicator therefore gives exactly the one
in `leviStableCoefficient`.

## Common class values

For left and right labels of the same class, `coefficientTransport`
gives \(c_d=a_d c'_{m(d)}\) for the residual coordinates, where
\(a_d\) is the basis scale. By the local identification,
\(v'_{m(d)}=a_d v_d\). Commuting the scalar shows equality of the
products. Apply `sum_image` to the given injection to obtain right
support finiteness and equality with `auxiliary`.

The marked points of the orbits and the two fibre equivalences give
one left and one right representative in every class. Take the
auxiliary sum of the chosen right representative as the class value.
Each left representative compares directly to it. Each right one
compares through the chosen left representative. Finally use the
first assertion of `ordinaryLeviWeights` for the three global
coefficients and the two prescribed Weyl ratios to complete
`PairClasses`.
