# Conjugating data and embedded Levis together

`DatumConjugationStatement` gives the change of matrix coordinates used
in Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue I*, I.1.5 and I.3.4. It provides an action of the ambient dual
group on the endoscopic data for one reference cocycle. For $x$ in
the dual group the twisted parameter becomes $x\widetilde s x^{-1}$,
the actual cocycle is unchanged, and $x$ witnesses equivalence of the
data. In particular the extension is conjugated by $(x,1)$.

Each such change gives a bijection between the sets of embedded
`DatumLevi` indices. The smaller extension and both reverse commutants
are conjugated by the same element. This keeps track of the individual
embeddings before taking equivalence classes of pairs.
