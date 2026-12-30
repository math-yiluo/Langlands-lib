# Enlarging the set of Picard marks

Fix a coordinate at each point of a smooth separated curve over a
perfect field. Take an affine test algebra, a parameter on the curve
family and a commutative centralizer that is flat and locally of finite
presentation. Write \(U_s\) for the complement of the fibres at a finite
set \(s\) of closed points. For a Picard torsor \(B\) and a section \(w\)
over \(U_s\), `sectionLabels` takes the class of the disc restriction
framed by the puncture value at each \(x\in s\). This gives the
component formula of `PicardFrameComponent` without using a reference
Higgs bundle.

`extendLabels` views a tuple on \(s\) as a family on all points by
assigning the identity class `neutralLabel` outside \(s\). It is
injective by evaluation at the marks. For \(s\subseteq t\) the map
`awayShrink` is the inclusion \(U_t\to U_s\). The theorem
`extendLabels_shrink` gives

\[
 \operatorname{extendLabels}_t(\operatorname{sectionLabels}_t(B,w|_{U_t}))
 =
 \operatorname{extendLabels}_s(\operatorname{sectionLabels}_s(B,w)).
\]

At an old mark the puncture maps to \(U_s\) in just one way over the
curve family because the open immersion is a monomorphism. At a new
mark \(x\), the entire disc maps into \(U_s\). Indeed the residue field
coordinate disc is centred at \(x\) and every point of its spectrum
specializes to the closed point. The projection of the family disc to
the curve factors through this coordinate disc. Consequently the frame
at this puncture extends to the disc. `discFramePoint_extend` computes
this restriction by its two projections, and `framed_unit_of_extend`
uses the extending section to give an isomorphism from the trivial
framed torsor. At points outside \(t\) both sides are the identity by
definition.
