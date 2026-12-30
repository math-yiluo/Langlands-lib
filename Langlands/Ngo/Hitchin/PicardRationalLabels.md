# Local classes of a rational Picard frame

Let \(X\) be a smooth separated integral curve over a perfect field,
with Noetherian underlying space. Evaluate the family at the ground
field. Fix formal coordinates at the points of \(X\), a parameter,
and a commutative centralizer that is affine, flat and locally of finite
presentation. Let \(B\) be a Picard torsor and \(p\) a section of \(B\)
over the function field.

`rationalLabels` associates to \(p\) a family of local Grassmannian
classes. For any extension \(w\) of \(p\) to the complement of a
finite set of closed marks, `rationalLabels_open` identifies this
family with `frameFamily` of \(w\). In particular the family is trivial
off a finite set, as stated in `rationalLabels_finite`.

Such an extension exists by `exists_spreadAway`, since the torsor is
locally of finite presentation. To compare two extensions, take the
union of their sets of marks and restrict both sections to the new
complement. The torsor is affine over the curve family, hence separated.
Its sections agree on this complement by `genericAway_ext`. The result
`extendLabels_shrink` identifies both original families with the one
computed on the smaller open. This proves `frameFamily_eq_of_generic`
and establishes the formula for every choice of extension.

For a contracted product \(T\) of \(B,D\) with quotient map \(q\)
and generic sections \(p,r\), `rationalLabels_product` gives

\[
 \operatorname{rationalLabels}(T.Q,q(p,r)) =
 \operatorname{rationalLabels}(B,p)\operatorname{rationalLabels}(D,r).
\]

Extend \(p\) first and then extend \(r\) keeping all the initial marks.
The product of sections over the common open has generic value
\(q(p,r)\). The result follows by `frameFamily_product` on that open.
