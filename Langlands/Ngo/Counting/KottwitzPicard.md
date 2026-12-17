# The Kottwitz isomorphism for the completed neutral quotient

Let $U$ be the maximal unramified extension of the local field $F$ in its
separable closure, and $L$ the completion of $U$. Fix a torus $T/F$ and a
smooth integral model realizing the full bounded subgroup over $U$, with
relative identity component $D^0$. Write $I$ for inertia.

`KottwitzPicardStatement` gives a unique isomorphism
$$
T(L)/D^0(\mathcal O_L) \simeq X_*(T)_I
$$
subject to two conditions. On a point of $T(U)$ mapped into the quotient
through the canonical embedding $U\to L$, it agrees with the geometric
Kottwitz homomorphism. For every element of $\operatorname{Gal}(U/F)$,
the action on the quotient coming from the extended automorphism of $L$
corresponds to the residual action on cocharacters modulo inertia. The
statement takes the embedding with its defining formula and quantifies
over integrality witnesses for the extended automorphisms.

This is the local torus calculation underlying Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Lemma 3.9.4 (printed p. 51) and the component
comparison in Lemma 8.2.4 (printed p. 143). The derived formulation uses
`UnramifiedPicardStatement` to pass to unramified representatives and
`TorusNeutralKernelStatement` to identify their integral kernel. It does
not identify the cocharacter action with a particular cameral action.
