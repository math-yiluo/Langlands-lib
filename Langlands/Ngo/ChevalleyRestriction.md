# Restriction along the split maximal torus

`Langlands.Ngo.ChevalleyRestrictionStatement` expresses Theorem 1.1.1 of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), p. 8. Let $G$ be a split connected reductive group over $k$ given
with a `SplitPinning` $p$. The pinning supplies its maximal split torus $T$,
inclusion $i$, reduced root datum and base. The hypothesis `GoodCharacteristic`
uses that base. The restriction theorem asks for an isomorphism

$$
 k[\mathfrak g]^G \xrightarrow{\sim} k[\mathfrak t]^W
$$

induced by the actual inclusion. The statement includes uniqueness of the
isomorphism having this restriction property.

## Meaning of the invariant rings

`Lie.functionAlgebra G` is the symmetric algebra on the cotangent module at
the identity. For any commutative test algebra $A$, `Lie.evaluation G A`
evaluates its elements on the kernel of reduction on dual numbers.
`adjointInvariants G` consists of functions whose values at $\xi$ and
$\operatorname{Ad}(g)\xi$ agree for every $A$, $g\in G(A)$ and tangent
point $\xi$. Testing all algebras retains the group action over finite fields.
On the right, `toralInvariants k p.rootDatum` is the fixed subalgebra for
the Weyl action on the symmetric algebra of $k\otimes X^*(T)$.

`IsToralRestriction p r` specifies $r$ on the whole coordinate ring by
pullback along $d i$. For a torus tangent point $\xi$ over $A$ with
character coordinates $x$ as in `IsToralTangent`, it requires
$x\circ r$ to be evaluation at the image of $\xi$ under `Lie.targetMap`.
`IsChevalleyRestriction p e` requires such a pullback whose restriction to
adjoint invariants agrees with $e$ after inclusion of the Weyl invariants.

The related `Langlands.Algebra.HarishChandra.ChevalleyRestrictionStatement`
concerns homogeneous lifting in symmetric algebras of Lie algebras and their
Cartan subalgebras over algebraically closed fields of characteristic zero.
Its invariance condition on the lift uses the derivations induced by the Lie
bracket. The distinction matters in positive characteristic, where a
$p$-th power is killed by every derivation. The present formulation uses
the group scheme, functions on the Lie scheme and the full restriction
isomorphism under the printed bound.

## Characteristic map

For an isomorphism $e$, `characteristicMapOf p e` applies relative Spec to
the inverse followed by the inclusion of the invariant subalgebra. The
predicate `IsCharacteristicMap p χ` requires this description with an $e$
satisfying `IsChevalleyRestriction`. The two point formulas follow directly
from this predicate. `IsCharacteristicMap.adjoint_eq` uses that the image
of every quotient function is invariant. `IsCharacteristicMap.toral_eq`
uses the pullback equation for $r$ on the image of $e^{-1}$ and cancels
$e$ against $e^{-1}$. Both arguments use functoriality of relative Spec to
write composites as maps of algebras in the reverse order.

`IsCharacteristicMap.adjoint_hom` upgrades adjoint invariance to equality
of two scheme morphisms on the product of the group and Lie scheme. Its
action hypothesis identifies the action on affine tests with the adjoint
action on dual-number points. The proof tests the two maps on affine
schemes, splits each test point of the product using the projections and
uses surjectivity of `Lie.vectorPoints` to apply the point formula.
