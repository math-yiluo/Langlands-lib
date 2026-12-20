# The paired operator in the one-block chart

AGIKMS, *Local intertwining relations and co-tempered A-packets*,
§§6.3 and 6.5, use the paired maximal Levi operator both for the
extension calculation and in the diagram for the distinguished summand.
`StarBlockModelStatement` makes the identification of these two operators
explicit when working in the same coordinates.

Fix a one-block presentation and `StarKeyData` for the diagram. Suppose
the general linear chart \(Y\) and its irreducible class \(\tau\) agree
with the group and class assigned to the selected block. The first
assertion, assuming second countability for \(Y\) and the residual
group, gives a `PairedExtension.Model` on the ambient group of the
diagram. `IsBlockModel` identifies its parabolic, lift and operator at
every inducing class with the binary coordinates of `OneBlock`. The
operator includes both the normalized map and the Levi extension.
The class equality is heterogeneous because the classes are indexed by
the respective groups.

For any such model \(A\), let \(c\) be the class of the inducing
occurrence in the diagram. Given `StarAt`, the second assertion
identifies the diagram induction with \(A\)'s induction at \(c\) and
its paired operator with \(A\)'s paired operator. In particular there
is an equivalence \(j\) of the induced representations satisfying
\[
  j(M.\mathrm{paired}(f)) = A.\mathrm{paired}(c)(j(f)).
\]
Taking the chart and class from the principal endoscopic data requires
the two indicated identifications with the block. This result does
not infer those identifications from equality of parameter traces.
