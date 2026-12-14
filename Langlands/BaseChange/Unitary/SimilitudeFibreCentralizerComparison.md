# Compatible centralizers in a regular fibre

`HasSimilitudeCentralizerComparison` asks for a group isomorphism $e$ from
the ordinary centralizer of $x$ to the twisted centralizer of $y$ with a
compatibility condition. Given any coefficient map $f:R\to S$ over the base
field, write $m$ for the induced map on points. Whenever $c$ conjugates
$m(j(x))$ to $m(N_\theta(y))$, where the norm is the ordered product of
length $l$, the same $c$ must satisfy
\[
 c^{-1} m(j(p)) c = m(e(p))
\]
for every $p$ centralizing $x$. This implication imposes no existence
condition on $c$.

`SimilitudeFibreCentralizerComparison` applies this condition to a rational
ordinary trace representative in a definite division datum. It asks for these
comparisons on full adelic points and on rational points whose principal
adeles lie in the appropriate fibre. For the ordinary stable fibre, $j$ and
$\theta$ are identities and the length is one. For the stable norm fibre,
$j$ is the unit of Weil restriction and the twist comes from the chosen
generator. The statement concerns abstract groups.

The algebraic origin is the Gram description of stable classes in
`SimilitudeOrdinaryAdelicConjugator` and `SimilitudeTwistedAdelicWitness`.
The regular centralizer field remains commutative after tensoring. Two
conjugators differ by a centralizing unit, which gives the same action on
centralizing points after any change of coefficients.
