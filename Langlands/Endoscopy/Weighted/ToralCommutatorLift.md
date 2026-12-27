# Rational lifts of toral commutators

Let $T$ be a maximal torus of a connected reductive group $M$ with a chosen simply connected derived cover. Work over an algebraically closed extension $K/F$. Suppose $b∈T(K)$ is Galois fixed and $g∈M(K)$ satisfies $g^{-1}σ(g)∈T(K)$ for each $σ∈\operatorname{Aut}(K/F)$. Then $gbg^{-1}b^{-1}$ has a Galois-fixed lift to $M_{sc}(K)$. `TorusAbelianization.toralCommutatorLift` selects such a lift.

Write $g=zπ(x)$ and $b=tπ(y)$ with central factors using `exists_central_mul_lift`. The commutator of $x,y$ projects to the desired commutator. Both $x^{-1}σ(x)$ and $y$ project into $T$, since central elements belong to $T$. They therefore commute in the preimage torus. The element $y^{-1}σ(y)$ projects into the center, so it is central upstairs by `central_of_projection`. These two identities make the commutator of $x,y$ Galois fixed.

For rational points $u,v$ represented by $gbg^{-1}r,br$ with a common right factor $r$, the quotient $uv^{-1}$ is this commutator. The abelianization lemma `trivial_on_sc` now gives $χ(u)=χ(v)$ for every character presented by a dual cycle in the torus complex of $M$. This is the character comparison needed for a source extension on a Levi even when the covering map for the orbit calculation takes values in the cover of a larger group.
