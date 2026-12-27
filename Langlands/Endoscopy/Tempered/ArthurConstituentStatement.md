# The image of the generic constituent

AGIKMS, Appendix D.2, pp. 181–182, singles out the unique generic
irreducible constituent of the inductions from a Levi packet. The
operator used in the source distribution should preserve this
constituent and act on it by one. For classical groups the authors
refer to the induced comparison of Theorem 1.8.1(1), p. 27, together
with the inducing calculation of Lemma 6.3.1, pp. 106–107. The
connected lift and the use of the identity component for even
orthogonal groups follow the convention of Remark D.2.2.

`ArthurConstituentStatement` formulates the action intrinsically for
the selected connected inductions `Y.Y`. It assumes the signed source,
the specified packet realization with its Arthur operators, shifted
charts at the identity translation, and the connected geometry and
finite selection of `Y.Geometry`. The ambient calculation uses either
full heredity with `ConnectedLines` or `OrdinaryCells` at the trivial
split endpoint. The hypotheses include the analytic comparisons, the
generic member property and multiplicity one on the connected Levi,
and compatibility of the selected representations and paired operators
with the finite local models.

The conclusion puts the packet lift in the identity component and
gives a splitting of each selected induction into admissible
irreducibles. The finite selection already contains splittings on
the blocks from which the family is selected. Transport through the
given equivalences, including a possible twist by conjugation, gives
the splittings on `Y.Y`.

In this family there is exactly one generic occurrence \(a\), lying
over a generic inducing member with trivial label. `FixesGeneric`
gives the identity on its included copy. More precisely, for **every**
generic irreducible \(\pi\) and nonzero intertwiner
\(\iota:\pi\to Y.Y(d)\), the paired operator `Y.T d` fixes the image
pointwise. For some index \(i\) of the splitting at \(d\) one has
\((d,i)=a\), and the range of \(\iota\) equals the range of that
inclusion. Thus neither the inducing class nor the image can change
with the chosen realization of the generic irreducible.

This is a conditional consequence for the source family. It does
not construct the packet realization or the finite local models.
