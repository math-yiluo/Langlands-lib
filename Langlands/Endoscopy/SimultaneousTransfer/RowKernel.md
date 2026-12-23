# The finite group of rational classes

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ connected reductive over $F$. For a strongly regular twisted element $p$, take a regular model with full centralizer $i:Z\to G$. Suppose this morphism factors over $F$ through a torus. The hypothesis `ThroughTorus` allows $Z$ to be disconnected. It holds in particular when $Z$ itself is a torus.

`RegularModel.classSubgroup` is a finite abelian subgroup of $H^1(F,Z)$ with membership condition $i_*x=1$ in $H^1(F,G)$. The [pointed fiber](RowCohomology.md) is identified with this subgroup by `subgroupEquiv`, preserving the underlying cohomology class. These are coordinates for the columns of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.4.9, pp. 91–92, (4)–(5). The construction is derived using local duality.

## The subgroup property

The type `TorusH1` is defined on commutative group schemes. We use it on `full`, the full centralizer equipped with its commutativity proof. Given a factorization $Z\to T\to G$, `exists_obstruction` constructs the homomorphism

$$
 H^1(F,Z)\to H^1(F,T)\to (X_*(T)_\Gamma)_{\rm tors}
 \to (\pi_1(T)_\Gamma)_{\rm tors}\to (\pi_1(G)_\Gamma)_{\rm tors}.
$$

The second arrow is the [torus class map](../LocalDuality/TorusDuality.md). By [naturality and normalization of the reductive invariant](../LocalDuality/TorusRestrictionTheorem.md), the composite gives the invariant of the image under $i_*$. The unit maps to the neutral ambient class with invariant $1$. Uniqueness of the invariant and its injectivity show that the kernel is exactly the pointed fiber. This argument does not require quasi-splitness of $G$.

## Characters

`finite_full` uses finiteness of Galois cohomology for a commutative smooth affine group with toric identity component. The [finite recovery comparison](../LocalDuality/FiniteRecovery.md) converts the finite list of cocycles to locally constant classes, and the change of cochain formula proves surjectivity from the list. Consequently every complex character on the subgroup extends to $H^1(F,Z)$ by finite abelian duality (`extend_character`).

When the full $Z$ is a torus, `exists_dual` realizes every such character on the subgroup by a Galois-fixed dual torus element with the local evaluation cup normalization. It applies torus duality to an extension and lifts the resulting component to a fixed point. This last realization uses the torus hypothesis on $Z$ itself. The result for disconnected $Z$ here is the character extension, with no assertion that the same torus pairing suffices for that case.
