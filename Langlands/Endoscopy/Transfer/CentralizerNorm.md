# The norm on the stabilizer of a matching pair

A `NormChart` relates a target point $\delta$ and a source point $p$ by
putting them into pinned tori with one common parameter $t$. Write $P,Q$
for the two torus inclusions and $\xi$ for the quotient map. For a choice
of conjugators $x,y$ in `NormChart.Related`, `Graph` asks that a second
parameter $s$ identify points $a,b$ by

$$
xax^{-1}=P(s),\qquad yby^{-1}=Q(\xi(s)).
$$

Both the diagram for the original pair and this second parameter are
existential. In particular different instances of the relation can use
different choices of $t,x,y$.

`Canonical` says that on the full twisted centralizer of $p$ the relation
is the graph of a unique group homomorphism to the target group of points.
Its image lies in `neutralPoints i`, the image of the identity component
of the group represented by the specified inclusion $i$.

`CentralizerNormStatement` makes the following assertions.

* Over an algebraically closed field of characteristic zero, assume
  `NormChart.WeylCompatibility`, a regular source point, and a semisimple
  model for the target with toral identity component. For a related pair
  the stabilizer norm is canonical.
* For `NormData` over a field of characteristic zero, take regular source
  and auxiliary points. For a related pair after auxiliary projection,
  the assertion applies over the algebraic closure with the base change of
  any `Auxiliary.Projection` model. Moreover, translating the original
  points by `CentralNorm.Linked` central elements preserves `Graph` on
  every pair $a,b$. This last equivalence needs no matching hypothesis.

The statement isolates a geometric question common to the local measure
conditions in `SimultaneousTransfer.MatchingRows` and
`Transfer.ArchimedeanMatching`. In `NormData.LocalTransfer` the points in
these equations come from a homomorphism on neutral centralizers. In
`Archimedean.LocalTransfer` the target point comes by projecting the
value of a local chart on the auxiliary centralizer. Canonicity determines
these geometric target values wherever the equations hold. It asserts
neither descent of the homomorphism nor a comparison of Haar measures.
