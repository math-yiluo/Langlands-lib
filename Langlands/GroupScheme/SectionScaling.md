# A commuting action on the group over a section

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3, p. 31,
uses the lift to \(J\) of scalar dilation on the characteristic base.
`SectionScalingStatement` isolates a general version of this lifting problem.

Suppose \(G\) acts on \(Z\), \(\chi:Z\to C\) is invariant and
\(\epsilon:C\to Z\) is a section. Let \(J\to C\) be the flat stabilizer
of the section. Assume \(G\) separated, the orbit map \(G\times C\to Z\)
quasi-compact and schematically dominant, and an equivariant comparison
\(f:\chi^*J\to I\) extending canonical transport on an open containing
the orbit. Let a flat group \(H\) act on \(Z\) and \(C\) compatibly with
\(\chi\), commuting with \(G\) on \(Z\).

There is a unique action \(\sigma\) of \(H\) on the total space of \(J\)
with the following properties on arbitrary tests.

* The projection to \(C\) is equivariant.
* Translation by \(h\) acts by homomorphisms \(J_c\to J_{hc}\) on points.
  Here `totalPoint` views a point over \(c\) in the total space.
* For every \(x\) and \(j\) over \(\chi(x)\), the elements of \(G\)
  obtained by evaluation satisfy \(f_{hx}(\sigma(h,j))=f_x(j)\).

The section itself need not be \(H\)-equivariant.
