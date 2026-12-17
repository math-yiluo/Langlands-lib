# Unit and associativity of twists

This is part of the groupoid action of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §2.2, p. 31. It works for the balanced twists
associated to any conjugation-equivariant extension from a commutative
section group. All objects have the same invariant parameter.

`SectionTwistConstraintsStatement` asserts two existence and uniqueness
properties. A section \(s\) of the twisting torsor gives a unique arrow
from the original object into the twist taking \(t\) to \([s,t]\).
For twisting torsors \(P,Q\), twisting by the contracted product
\(P\otimes Q\) admits a unique arrow to twisting first by \(Q\) and then
by \(P\) taking \([[p,q],t]\) to \([p,[q,t]]\). Both arrows belong to
the quotient groupoid, so they are isomorphisms preserving the map to
the action space. The statement applies to arbitrary given presentations.
