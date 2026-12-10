# The strongly regular fibres of Levi conjugation

The map `leviConjugation` takes a class of \((x,z)\) to \(x^{-1}zx\) in
the zero group. Here the Levi slice is \(MA\cap{}^0G\), and the class is
for simultaneous left translation of \(x\) and conjugation of \(z\) by
the Levi slice.

The equivalence `leviConjugationFiberEquiv` indexes the fibre at a
strongly regular element \(g\) by any finite set satisfying
`IsLeviClassRepresentatives`. For each representative \(z\), choose
\(x\in{}^0G\) with \(z=xgx^{-1}\). Then \(z\) lies in the Levi slice,
and the class of \((x,z)\) belongs to the fibre.

Equality of classes gives a Levi conjugation between representatives,
so uniqueness in `IsLeviClassRepresentatives` gives injectivity. For
surjectivity, a point in the fibre has a Levi coordinate conjugate to
one of the representatives by an element of \(MA\). Projection along
the central split component takes this conjugator to \(MA\cap{}^0G\)
and preserves its action on the Levi slice. Two choices of the first
coordinate for the same Levi element differ on the left by an element
of its centralizer. Strong regularity forces that centralizer to fix
the fixed Lie algebra pointwise, which includes the parabolic split
part. The difference therefore lies in the Levi slice.

This is the finite-fibre calculation for the subgroup conjugation
quotient. It uses `IsLeviClassRepresentatives`, `zeroProjection`, and
the centralizer condition in `IsStronglyRegular`.
