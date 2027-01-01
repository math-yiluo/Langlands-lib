# Frobenius on the group of components

The global sum of local orbit indices in the argument for Halleck-Dubé, Theorem 16.6, uses arithmetic coinvariants. A geometric description of the Picard group instead gives geometric coinvariants with a Frobenius action. This module proves the algebraic comparison conditional on the geometric description and the relation between the two monodromy images.

`ToralMonodromy.ComponentMonodromy m δ σ` identifies the additive form of a commutative group $C$ with the cocharacter coinvariants for geometric monodromy $δ$. It requires inclusion of that monodromy image in the arithmetic one, a lift inducing $σ$ on $C$, and a factorization of each arithmetic image element as a geometric element times a nonnegative power of the lift. The map `component` sends a cocharacter to its geometric class in $C$.

`ComponentMonodromy.equiv` identifies the Frobenius twist quotient of $C$ additively with `Classes m`. The map from geometric to arithmetic coinvariants is invariant under the lift on cocharacter representatives and hence on all components. This gives `read` on the twist quotient. Conversely, the twisted component of a cocharacter is unchanged by the lift, hence by each nonnegative power, and also by geometric monodromy. Factoring an arbitrary arithmetic element shows that this assignment descends to `write` on arithmetic coinvariants. Surjectivity of both projections gives the two inverse identities. `equiv_component` computes the comparison on every cocharacter.

The argument is a quotient calculation for the comparison in §16.4. Its hypotheses include the geometric identification and the Frobenius convention. It does not construct a Picard scheme or prove a geometric component theorem.
