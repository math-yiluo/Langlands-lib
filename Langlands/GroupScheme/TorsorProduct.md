# Units of twists and the product of commutative torsors

For a twist \(q:P\times_S Y\to Z\), a section \(s\) of \(P\) induces
an isomorphism \(Y\to Z\) by \(y\mapsto q(s,y)\).
`IsTwist.sectionIso` constructs its inverse by evaluating the inverse
of `pointEquiv` on the identity of \(Z\), using the restriction of
\(s\) to \(Z\). Applying `pointEquiv` once more on \(Y\) proves the
other inverse equation. For a twist of a \(G\)-torsor \(R\) this
isomorphism is \(G\)-equivariant, giving `TwistedTorsor.unitHom`.
The composite with a descended section is the original section.

For two left torsors \(P,R\) under the same group \(H\),
`ContractedProduct` records a torsor \(Q\) and a representative map
\(q:P\times_S R\to Q\) with
\[
 q(hp,r)=h q(p,r)=q(p,hr)
\]
on every test scheme. The pair of the first projection and \(q\)
must trivialize this product over \(P\).

If \(H\) is commutative, inversion gives the auxiliary left action
\(h*r=h^{-1}r\) on \(R\), commuting with its torsor action.
The balanced equation above then gives diagonal invariance for this
auxiliary action. Conversely the diagonal invariance of a twist by
this action, applied to \((p,hr)\), gives the balanced equation.
`ContractedProduct.nonempty` uses this observation to **reduce**
existence for affine commutative \(H\) to `TwistedTorsorStatement`.
The reduction assumes that statement.

The twist interpretation also proves `existsUnique_desc` for balanced
maps to any scheme over \(S\), the effective epimorphism property of
\(q\), and equality tests on representatives. `ContractedProduct.unitHom`
specializes the section isomorphism to give the left unit after choosing
a section of \(P\).
