# The pinned torus modulo the centre

Let $D$ be the matching datum, $Q$ its root lattice, and $S$ the acting
group. Over the algebraically closed geometric field $K$, a matching
chart gives a homomorphism from the pinned torus into $S$. We construct
its adjoint counterpart and the maps needed to lift integral conjugations.

## Restriction to root values

The map from pinned points to $\operatorname{Hom}(Q,K^\times)$ is
surjective by `Ngo.Local.imageDual` for the inclusion of the root lattice.
The centre condition in `LieMatchingChart.agree` places its kernel in the
kernel of the pinned homomorphism composed with $S\to S/Z(S)$.
`LieMatchingChart.adjointTorus` thus takes a system of root values to the
class of any pinned lift. `adjointTorus_roots` computes this class.

## Ambient characters

For the pinned Galois action, the characters $(q,0)$ of the enlargement
form a stable copy of $Q$. `LieTorusTwist.pinRoots` is its action,
identified on the original lattice by `pinRoots_val`.
`LieAmbientRoots` uses an equivariant map $i:Q\to M$ whose dual is
surjective. For a standard Levi, `LieAmbientRoots.standard` uses the
simple root inclusion. Equivariance is checked on simple roots, and
[the projection to the Levi roots](LieLeviLift.md) gives the dual lifts.

`LieMatchingChart.ambient` constructs `LieAmbientPinning` when the pinned
action and the action on $M$ are unramified. On the enlarged pinned torus
and the ambient torus, the maps to $S/Z(S)$ restrict points along
$q\mapsto(q,0)$ and $i$, respectively, and then apply `adjointTorus`.
The first restriction kills the auxiliary centre and gives the adjoint
class on original pinned points. For an enlarged cocharacter $b$, choose
$m$ with $m(i(q))=b(q,0)$. This equality persists for every pair of
corresponding Galois translates by equivariance of $i$ and `pinRoots_chars`.
The [power formula](LieLatticeEvaluation.md) therefore gives the same
adjoint class on both sides for every splitting field unit. The choice of
$m$ need not vary equivariantly with $b$.
