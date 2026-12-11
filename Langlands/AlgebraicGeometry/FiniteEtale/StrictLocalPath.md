# Equivariant specialization paths through a strictly henselian local ring

Let \(T=\operatorname{Spec}R\) for a strictly henselian local ring \(R\),
and let \(q:T\to S\). A field-valued point \(s\) of \(T\) gives a fibre
functor on finite étale covers of \(S\) via \(s\) followed by \(q\).
`strictLocalSectionFiberEquiv` identifies its fibre at a cover \(Y\) with
the lifts \(T\to Y\) of \(q\).

Pulling the cover back to \(T\) reduces existence to the lifting of a
geometric point to a section of a finite étale cover of \(T\). To see
uniqueness, the image of a section of this pulled-back cover is open
because the cover is étale and closed because it is separated. If a
second section meets that image at the given point, its inverse image of
the section image is a nonempty open and closed set. Specialization to
the closed point of \(T\) and generalization from it show that this
inverse image is all of \(T\). Thus the second section factors through
the first and the common projection forces them to agree.

`strictLocalPath` uses this equivalence at two field-valued points to
transport a lift through its common extension. The construction is
natural under postcomposition in the finite étale cover.
`strictLocalPath_equivariant` compares precomposition by automorphisms
of the two points which commute with one endomorphism of \(T\) over \(S\).
Both actions come from precomposing the common lift by that endomorphism.
