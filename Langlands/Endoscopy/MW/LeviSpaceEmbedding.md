# Embedding endoscopic twisted spaces at aligned origins

`LeviSpaceEmbeddingStatement` gives a construction on geometric points
for the Levi inclusion and forward correspondence of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3,
p. 60 following (1).

Use `LeviNorm.AlignedOrigins` for a twisted source inclusion $L$, a
closed target subgroup $i:J\to H$ over $F$ and norm charts $n,N$ with
identity target twists. Let $S,T$ be induced endoscopic spaces satisfying
`SpaceNorm.Independent`, so the torus formula is compatible with changing
the pinned origin. Fix aligned origins $e,E$. There is a unique map of
geometric point sets satisfying the coordinate formula
$$
f([g,e])=[i(g),E]
$$
and `LeviNorm.EmbedsSpace`. In this formula the second entry denotes the
class of the indicated origin in the twisted centre.

`EmbedsSpace` asks that $f$ be injective and intertwine both group
actions and conjugation via $i$. It must commute with Galois descent and
both preserve and reflect the property of being fixed by all Galois
elements. Finally for every $b\in S$ and $a$ in its geometric matching
image, $L(a)$ belongs to the geometric matching image of $f(b)$.

This statement concerns the full geometric matching relation. Passing
to rational pairs on the ambient strongly regular locus requires the
corresponding regularity condition. Uniqueness here fixes the two
origins and the coordinate formula.
