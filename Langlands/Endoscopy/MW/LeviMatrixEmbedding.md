# Embedding of induced spaces from a matrix norm square

`Langlands.Endoscopy.MW.LeviMatrixEmbeddingStatement` is a step in the
construction of the endoscopic Levi embedding of Mœglin and Waldspurger,
volume 1, I.3.1 and I.3.3, page 60 after (1).

Let $A$ be a twisted Levi space in characteristic zero and fix a Levi
chart. Suppose the matrix norms $N,P$ on the Levi and ambient sides
form a `NormSquare` over a lattice isomorphism $f$. Let $i:J\to H$ be
a closed inclusion of the endoscopic groups realizing $f$ on the
cocharacters of their pinned tori. Give both groups induced endoscopic
spaces $U,V$ for the respective source pinnings and twists, with norms
independent of the choice of pinned origin.

Then there exists a map $j:U\to V$ on geometric points satisfying
`LeviNorm.EmbeddingSquare`. In particular it is injective, intertwines
the two actions and Galois descent, preserves and reflects fixedness,
and sends matching pairs to matching pairs along the inclusions.
There are pinned origins at which $j$ applies $i$ to the group
coordinate. The square includes isomorphisms of the source and target
torus point groups compatible with the norm maps. These give the
torus comparisons used when moving to fixed-point charts.
