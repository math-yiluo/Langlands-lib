# Cocharacters and split places of a quadratic norm-one torus

Let $E/F$ be a quadratic extension of a number field. The group scheme
`QuadraticNormOne.torus F E` is the kernel of the norm from
$\operatorname{Res}_{E/F}\mathbb G_m$ to $\mathbb G_m$. We compute the
ordinary coefficients of this example for Kaletha, *Global rigid inner
forms and multiplicities of discrete automorphic representations*, §3.7,
Theorem 3.7.3 and Corollary 3.7.4 (p. 47).

The Library equivalence `WeilGm.normOneSeparableEmbeddingCocharacterEquiv`
identifies its geometric cocharacters with sum-zero integral functions on
the two embeddings into $\bar F$. Choose one embedding $\tau$. The two
values are opposite, so the lattice is isomorphic to $\mathbb Z$.
Equivariance identifies the action with permutation of the two coordinates.
It fixes every cocharacter when $\tau$ is fixed and negates every
cocharacter otherwise. The identity quotient gives the full inner lattice,
yielding `signLattice`.

`negatesAt_iff` uses the description of the stabilizer as the image of the
local Galois group. This stabilizer contains an element acting by negation
exactly when some local Galois element moves $\tau$. For embeddings
admitting an admissible tower there is such a place (`exists_negatesAt`).
Indeed, transitivity supplies a global element interchanging the embeddings.
At a finite level through which the coefficient action factors, the
coverage of elements from Conditions 3.3.1(4) supplies a local element
with the same image.

Finally `not_negatesAt_iff` identifies the complementary case with the
existence of an $F$-embedding $E\hookrightarrow F_v$. If all local Galois
elements fix $\tau$, its composite into $\overline{F_v}$ has image in
$F_v$ by the fixed-field theorem. Conversely an embedding into $F_v$
gives a fixed point for the local action on the two embeddings into
$\overline{F_v}$. A permutation of two points fixing one fixes both.
This argument includes the infinite places.
