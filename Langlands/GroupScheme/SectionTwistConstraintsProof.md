# Descent of the unit and associator

`sectionTwistConstraints` proves the constraint formulas for the action
described in Ngô §2.2. Express each balanced presentation as a diagonal
quotient using the inverse section action. For a section of the twisting
torsor the ordinary torsor unit isomorphism preserves the equivariant map
by the descent equation. Its formula determines it on the identity point.

For associativity, the quotient by \(Q\) carries a residual action. Check
the invariance needed for the next twist locally on representatives
\([q,t]\). The residual action acts on \(t\), the equivariant map has
the same value at \([q,t]\) and \(t\), and hence the two section operators
coincide. Balance of the second twist gives invariance. This makes
`TwistedTorsor.associator` applicable. Testing on triple representatives
and using the descent equation for each twist proves preservation of
the equivariant map. Uniqueness follows from the torsor associator formula.
