# When a single matching row suffices

The character inversion of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.4.9, pp. 91–92 motivates the
[finite tests](FiniteChanges.md). Here is a special case obtained by
eliminating both indexing sets.

For a regular source point $p$, `Covered` asks for an elliptic datum and
a regular rational point of its auxiliary space whose projection matches
$p$. This is equivalent to having a row through $p$. Indeed a match
with $p$ already provides [relative strong regularity](NormParameters.md),
which is the additional restriction on the index. One way to obtain
coverage is a homomorphism agreeing on pinned coordinates with the
norm and intertwining the twists, provided all lifts of the image of
$p$ are regular. Surjectivity in the auxiliary action supplies a lift.

Let $A$ be the full twisted centralizer, enclosed in a maximal torus $T$.
`TrivialTests` requires $H^1(F,T)$ trivial and the map
$H^1(F,A)\to H^1(F,T)$ injective. By [local duality](PermutationTorus.md)
the first condition makes the component test empty. The second alone
makes the set of prime lines empty for every exponent. Indeed the torus
transporter of any sample represents a class mapping to the identity in
$H^1(F,T)$. Injectivity makes the class neutral. This forces rational
conjugacy, contradicting the definition of a prime test point.

Suppose every essential $p$ admits such a torus. In
`cycleTests_iff_covered`, take a singleton set of rows through each $p$
given coverage. For the required exponent, base change commutes with
iteration of the twist by induction, so finite geometric outer order
supplies a positive exponent. Both change conditions are vacuous. In
the reverse direction, the row set in the tests is nonempty even
without cohomological hypotheses.

Sufficient conditions for `TrivialTests` are a permutation summand on
cocharacters and either an inner twist over the algebraic closure of a
connected reductive group or a restriction preserving
[product factors](FixedFactors.md). In particular one can use split
torus coordinates for which the restriction takes every projection to
a projection. The criterion does not treat general nontrivial cohomology
or establish coverage for arbitrary families.
