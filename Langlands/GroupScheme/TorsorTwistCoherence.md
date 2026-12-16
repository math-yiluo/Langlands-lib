# Compatibility and coherence of twisting

Fix a commutative group scheme \(H\) and a group scheme \(G\) over \(S\).
Write \(P*P'\) for a given contracted product of \(H\)-torsors and
\(P\cdot R\) for a given twist of a \(G\)-torsor carrying an \(H\)-action.
An iterated twist uses the residual action induced by the action on \(R\).
Every product and twist in the formulas can be chosen separately.

`TwistedTorsor.map_compatible` shows that the arrow induced by a change of
the two torsors respects residual actions when the arrow on \(R\) respects
the \(H\)-actions. This follows locally from the representative formula.
`unitHom_compatible` proves the analogous assertion for insertion of a
chosen section. The unit comparison is natural in \(R\), and the
associator is natural in all three arguments by `associator_naturality`.

The coherence assertions are internal consequences of the same formulas.

* For the triangle, choose a section of \(I\). From \(P\cdot R\), insert
  it on the right of \(P\) using `ContractedProduct.rightUnitHom`, then
  reassociate. The result agrees with inserting it directly in front of
  \(R\) in \(P\cdot(I\cdot R)\). Both maps send a representative
  \([p,r]\) to \([p,[s,r]]\).
* For the pentagon, start at \(((P*P')*P'')\cdot R\). Two applications
  of the twist associator agree with first applying the product
  associator and then applying the outer and inner twist associators.
  Use `triple_ext` and locally lift the \(P*P'\) point to a pair.
  On those representatives both composites have value
  \([p,[p',[p'',r]]]\).

The proofs use the specified products and twists as inputs and require
no global choice of representatives.
