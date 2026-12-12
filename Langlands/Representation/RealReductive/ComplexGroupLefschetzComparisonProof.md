# Proof of the matrix group comparisons

`complexGroupLefschetzComparison` uses the characterization of the maximal
compact subgroup as the fixed subgroup of the Cartan automorphism. For
conjugate transpose this is the defining equation of the unitary subgroup.

In the full unit group each algebra element lies in the Lie algebra, since
all points of its one-parameter exponential curve are units. Extend a
compactly supported smooth function by zero to the ambient algebra. Near
a unit \(g\) use the local inverse of the exponential at \(1\) on \(g^{-1}x\).
In these coordinates the extension is the given smooth function in the
exponential chart at \(g\). Near a nonunit the image of the compact support
is closed and omits the point, so the extension is locally zero. Composition
with the linear matrix-coordinate map gives the required entrywise extension.

Rewrite the compact subgroup and use the equivalence between finite generation
and finite dimension for subspaces of complex vector spaces. For Haar
measures, lift the measure by the inverse of `Subgroup.topEquiv`. The
equivalence preserves Haar measure, integrability, and integrals under
transport. This identifies the integrated operators, leaving their
trace-class and trace conditions identical.
