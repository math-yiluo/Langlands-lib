# Extending a frame on the geometric curve

Let $X/k$ be a smooth separated curve over a perfect field. Assume the
geometric curve $Y=X_{\bar k}$ is integral and its space is noetherian.
Choose a formal coordinate at each closed point $x$ of $X$. The diagram
`CurveFrame.diagram` uses the family discs with coefficients
$k(x)\otimes_k\bar k$. It keeps all branches above $x$ together. It takes
as input maps from the punctures to the generic point of $Y$ over $Y$.

`section_of_frames` applies to an affine target locally of finite type
over $Y$. A generic section and sections over all the discs that agree
on the punctures imply the existence of a global section. In particular,
`extend` proves the section condition for a torsor under an affine group
scheme when its transition is the identity.

To see this, spread the generic section to its open domain. The complement
is a finite set of closed points by the dimension bound on the geometric
curve. The projection $Y\to X$ is integral by base change of the algebraic
extension of fields. Its image of each exceptional singleton is closed.
Mark these finitely many images on $X$ and restrict the spread to the
complement of their fibres. This is `spread_places`.

On a common test over the generic point and the open complement, both
sections are restrictions of the spread. The two maps to the domain of
the spread coincide by cancellation of its open immersion. Thus on each
marked puncture the open section agrees with the specified disc section.
The coproduct identities assemble these equalities on the disjoint union
of punctures. The family disc theorem gives a Cartier patch for these
marks. Apply the affine arrow gluing theorem to the identity of $Y$ as
the flat affine source. The four local squares for this source are
identity pullback squares, giving the required section.
