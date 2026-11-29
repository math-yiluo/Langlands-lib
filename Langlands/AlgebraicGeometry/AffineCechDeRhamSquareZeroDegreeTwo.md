# Corrected pullback in total degree two

Let \(R\) be a commutative ring and \(I\subset R\) satisfy \(I^2=0\).
Choose a `LocalPullbacks I β` system on two affine open covers. Its
vertexwise \(R\)-algebra maps commute with restrictions at the selected
vertex and agree modulo the extended ideal on each overlap.

Pull every component through the first vertex of each tuple. In the function component on triples,
subtract the contraction of the one-form on the last edge against the
difference between the second and first local lifts. In the one-form component
on pairs, add the contraction of the two-form at the second vertex against
that difference. The chart component is ordinary pullback of the two-form.
These are the total-complex signs extending the degree-one comparison of
Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, 14 March
2021 revision, Proposition 2.1.6.4.

The triple calculation uses the telescoping difference derivations and
naturality under restrictions. The pair calculation uses the one-form homotopy
identity with its two-form contraction term. The chart formula follows from
naturality of the exterior differential. Together the identities show that the
total differential out of degree one commutes with the corrected maps, giving
`degreeTwoQuotientPullback` on the quotient by total boundaries.
