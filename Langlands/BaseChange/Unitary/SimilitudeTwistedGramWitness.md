# Twisted Gram witnesses

Fix a similitude $g$, identify its algebra centralizer with $P$, and suppose that the involution gives the quadratic norm from $P$ to $K$ on that centralizer. Work over $L\otimes_k R$ with generator $\sigma$. A `TwistedGramWitness` for $y$ records a unit $W$ conjugating its ordered norm to $g$, equality of their multipliers, a centralizer unit $b$ with $Wy=b\sigma(W)$ and the parameter $d$ representing $WW^*$ in the fixed algebra.

`exists_twistedGramWitness` constructs this data. Rotation of the ordered norm gives a conjugacy between it and its translate by $\sigma$. Thus $Wy\sigma(W)^{-1}$ commutes with $g$. The usual Gram construction for conjugacy supplies $d$.

Writing $x=(b,\mu(y))$, `resolution_eq` applies the scalar Gram criterion to $W$ and $\sigma(W)$ to give $q(x)=d/\sigma(d)$, where $q$ is the quadratic norm divided by the multiplier. Given a second witness with conjugator $V$, any twisted conjugator $r$ intertwines the ordered norms because $\sigma^l(r)=r$. This puts $WrV^{-1}$ in the centralizer. `isTwistedConjugate_iff` then applies the group calculation of `SimilitudeTwistedGramComparison` to identify twisted conjugacy with equivalence of the two pairs $(x,d)$ in the cyclic resolution.

`exists_conjugator_iff` keeps an arbitrary condition on the transported unit and multiplier. Specializing it to the constant true predicate gives the comparison without additional conditions.
