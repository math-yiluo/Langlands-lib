# Rigidification for open subgroups

`Langlands.Ngo.Hitchin.OpenRigidifiedStatement` is a relative criterion for the group of framed torsors. Its application is to the intermediate Picard stack $\mathcal P'$ in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.5, p. 98. Ngô considers torsors for the neutral group $J_a^0$ as well as for $J_a$. The criterion is a derived result for an arbitrary open subgroup. It uses the injectivity at the mark that `KostantPointedEvaluationStatement` supplies in the pointed setting of §5.3.1.

Let $X$ and $A$ be schemes over $B$, let $C$ be over $X$, and take a parameter $a$ on $A\times_B X$ with values in $C$ over $X$. Fix a mark $x:A\to X$ over $B$. Let $J$ be a smooth affine commutative group scheme over $C$ and let $i:J'\to J$ be a homomorphism of commutative group schemes over $C$ whose underlying map is an open immersion. Assume that on **every** $A$-scheme $T$, sections of the pullback of $J$ over $T\times_B X$ are determined by their restriction to the marked section.

The conclusion `HasMarkedRigidity X J' a x` of [KostantPointedEvaluation](KostantPointedEvaluation.md) has the following content.

* Evaluation for $J'$ is injective on all tests. Isomorphism classes of $J'$-torsors with a trivialization at the mark form an fppf sheaf on $A$.
* A `RigidifiedRepresentation` for $J'$ exists if and only if a scheme smooth over $A$ represents these classes. The group law must correspond to contracted products, and there is at most one isomorphism between two framed objects.
* For each further commutative coefficient group equipped with a monomorphism of underlying schemes over $C$ into $J'$, evaluation is injective and morphisms of framed torsors are unique when they exist.

No affineness of $J'$ is assumed. The criterion leaves the construction of the smooth representing scheme as a separate problem. All assumptions concern the given parameter and mark, so there is no degree condition or assertion about existence of a suitable mark.
