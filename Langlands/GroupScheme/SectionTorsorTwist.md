# Twisting over a fixed parameter

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2, p. 31,
uses the map from the pullback of the regular centralizer to the universal
centralizer to twist objects of the adjoint quotient stack. This statement
isolates the construction on objects for a general action with such a map.

Let \(c:T\to C\) be the parameter, \(H\) the section stabilizer pulled back
along \(c\), and \(Q\) a left \(H\)-torsor. Let a left \(G_T\)-torsor \(P\)
and its equivariant map \(a:P\to Z_T\) represent the object to twist.
`SectionTorsorTwistStatement` asks for a quotient object over the same
parameter and a map \(q\) from \(Q\times_T P\) to its torsor. The pair
\((\mathrm{pr}_1,q)\) is an isomorphism, so over \(Q\) this identifies
the two torsors. On test points the balance law reads
\(q(hr,t)=q(r,f_{a(t)}(h)t)\), where `sectionOperator` evaluates the
comparison in \(G_T\). The map \(q\) respects the \(G_T\)-action and the
new equivariant map pulls back to \(a\) on the second factor.

Both groups are assumed affine and the section stabilizer commutative.
There is no orbit restriction on \(a\). The statement concerns existence
of the object and its presentation, without functoriality or action laws.
