# Chevalley restriction for a split pinned group

`Langlands.Ngo.chevalleyRestriction` proves `Langlands.Ngo.ChevalleyRestrictionStatement`. This is the restriction isomorphism of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Théorème 1.1.1, pp. 8–9, for the specified split pinning and under `GoodCharacteristic`. Adjoint invariance is tested on points over all commutative algebras over the field. The argument allows finite ground fields.

## The restriction homomorphism

Write $C$ for the coordinate ring of the Lie algebra and $S$ for that of the toral Lie algebra. `ChevalleyTorus` constructs the unique homomorphism $r:C\to S$ compatible with inclusion on all tangent vectors, and proves that it carries adjoint invariants into Weyl invariants. This uses representatives of the actual Weyl action in the normalizer.

By `ChevalleyDominance`, a conjugate of a toral Lie element over some extension field gives an injective evaluation of $C$. In particular two adjoint invariants with the same restriction have the same value at that conjugate, hence agree.

## Lifting an invariant

Let $f$ be a Weyl invariant. The goal is to find $F\in C$ whose value at $\operatorname{Ad}(g)\xi$ is $f(\xi)$ on every toral vector $\xi$ and group point $g$. By `ChevalleyChart` it suffices to do this at field points for which $e:C\to L$, evaluation at this conjugate, is injective.

For such a point, `ChevalleyIntegral` gives integrality of $f(\xi)$ over $e(C)$. Let $i,j:L\to A$ be algebra maps agreeing on $e(C)$. The two conjugates obtained by applying $i,j$ coincide, since evaluation determines the vector. Consequently $j(g)^{-1}i(g)$ carries the first toral vector to the second under the adjoint action. By `ChevalleyConjugacy`, the two values of $f$ agree. The compatibility holds even when $A$ has nilpotents, in particular for $A=L\otimes_{\operatorname{Frac}(e(C))}L$.

The descent lemma in `ChevalleyDescent` now gives $f(\xi)\in e(C)$ using integral closedness of the polynomial algebra $C$. Thus the field lifting condition holds. The specialization and invariance lemmas in `ChevalleyChart` supply an adjoint invariant $F$ satisfying the required identity over all test algebras. Taking $g=1$ at the universal toral vector gives $r(F)=f$.

The induced homomorphism on invariants is therefore bijective and defines the required algebra equivalence. Any equivalence satisfying the same specification agrees on every element by uniqueness of $r$.
