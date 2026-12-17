# The group law and evaluation on a representing scheme

`Langlands.Ngo.Cameral.mkTwistedFixed` constructs `TwistedFixed A` from a
smooth affine scheme $N$ over the twisted quotient $B$, a natural family of
bijections $e_c$ between its points over each parameter $c$ and the
families in the original torsor, and bijectivity of `reframe` for every
auxiliary change of torsor. The bijections $e_c$ are between sets. The
construction supplies the group law on $N$.

For a scheme $T$ over $B$, its structure morphism is a parameter on the
underlying scheme over $S$. The families at these parameters form a
presheaf of commutative groups with restriction `familyRes`. Naturality of
$e$ makes $N$ a representative of the underlying presheaf of sets.
`CommGrpObj.ofRepresentableBy` therefore gives a commutative group object
over $B$. Its multiplication corresponds to the product of the families of
the two projections from $N \times_B N$. Pulling that formula back along a
pair of points proves that $e$ preserves multiplication on these tests.
For an arbitrary parameter $c$ on a scheme over $S$, the identity of its
underlying scheme compares it with the test over $B$ defined by $c$.
Naturality along that map gives multiplicativity for $e_c$ as well.

Evaluate $e_c(x)$ on the identity of the test and the supplied frame.
The family laws give equivariance and, together with naturality of $e$,
compatibility with restriction. By `mkTwistedFixed_family`, restricting
$x$ and evaluating on all frames recovers $e_c(x)$. In auxiliary frames the
result is its image under `reframe`, so the two bijections give `IsFixed`.

This is the formal passage from representability to the group and evaluation
in the family formulation of Ngô, *Le lemme fondamental pour les algèbres
de Lie* (2010), Lemmas 2.4.1 and 2.4.4, pp. 33 and 35. The construction
works for the discrete torsors of `CameralTwistedFixed`. It takes the
representative, its smoothness and relative affineness, and invariance under
change of torsor as inputs.
