# Twisted Frobenius on a geometric truncation

Let $S$ be a Lang subgroup in $G$, let $A$ be a commutative Frobenius
centralizer with principal subgroup $R$, and let $e:J\to G$ be the chosen
homomorphism. `GeometricCut` is a predicate on $G/S_{\rm int}$ invariant
under $R$. It serves to impose integrality and truncation at the full
geometric level. Its groupoid is the action category of $R$ on the retained
points. We take $R$ inside `A.lifts`, as in `FrobeniusCentralizer`.

`principalFrob` restricts the centralizer Frobenius to $R$. If Frobenius is
bijective on the ambient group and reflects membership in $R$, every
principal element has a unique principal preimage. Similarly `frobCoset`
descends the group Frobenius $F$ to the integral quotient by stability of the
level. For bijective $F$ reflecting membership in the level, it preserves and
reflects the coset relation and induces a permutation.

For $j\in J$, the hypotheses `Twist` specify equivariance of $e$, bijectivity
on principal elements and on geometric cosets, and preservation in both
directions of the cut by $x\mapsto e(j)F(x)$. This map restricts to a
permutation of retained points. It intertwines the principal action with
Frobenius on principal elements because $e(j)$ commutes with their images.
`Twist.functor` uses these permutations on the action category, so the map
on arrow labels is Frobenius itself.

By `Ngo.Counting.readTwist_isEquivalence` the groupoid of fixed structures
for this endofunctor is equivalent to the action category on pairs $(x,r)$
with $e(rj)F(x)=x$ in the integral quotient. An arrow labelled $a\in R$
acts on the pair by $(e(a)x, ar F(a)^{-1})$. This is `Twist.readEquiv`.
