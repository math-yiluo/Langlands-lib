# Proof of branch evaluation on the fixed Weil group

The theorem `fixedWeilDescent` proves
[`FixedWeilDescentStatement`](FixedWeilDescent.md). Write \(B=F\otimes_R C\)
for the generic algebra of a finite \(R\)-algebra \(C\). Apply
`orbitTorusDescent` to \(B\) with its generic action, the chosen point
\(x:B\to L\) and the given monodromy. The hypotheses on the dimension,
the orbit of \(x\) and the surjection onto \(\operatorname{Gal}(L/F)\)
are exactly those required for this application.

For a cover algebra \(D\) and a test algebra \(A\), the auxiliary map
`unpack` uses an equivariant multiplicative equivalence
\(D\otimes_R A\simeq E\) to transport `FixedWeil.points` at \(A\) to
`orbitTorus` over \(E\). Apply the equivalence and its inverse to each
character value. Commutation with the group action ensures both resulting
characters are equivariant.

For the generic points use the symmetry exchanging \(C\) and \(F\). For
the sections on the normalized cover use the tensor unit isomorphism
\(\overline C\otimes_R R\simeq\overline C\), where \(\overline C\) is the
integral closure of \(R\) in \(F\otimes_R C\). The actions intertwine on
pure tensors and then on all elements by additivity. The evaluations become
those of `orbitTorusDescent`, so their injectivity and images follow by
transport along these equivalences. Thus the generic image consists of the
homomorphisms \(p:X\to L^\times\) with
\(p(\tau(\pi(i))m)=\theta(i)(p(m))\). The normalized image requires in
addition that every \(p(m)\) be integral over \(R\), including the inverse
\(p(-m)=p(m)^{-1}\).

To compare pullback with generic evaluation, check the equality before
applying the point \(x\). After interchanging the factors, the pure tensor
case is `NormalizedCover.generic_pullback`. For restriction of integral
sections, an elementary tensor \(c\otimes a\) with \(a\in R\) gives the
product of the scalar \(a\) and \(c\) in the generic algebra by either
route, using the tower of algebra maps through \(F\). Tensor induction
extends both formulas to all character values.
