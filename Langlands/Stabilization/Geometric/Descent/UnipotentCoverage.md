# From unipotent classes to rational pairs

Arthur, *A stable trace formula II. Global descent formulas*, §1,
(1.4), sums unipotent coefficients on the group attached to a rational
semisimple class. The raw rational coefficients in *A stable trace
formula I. General expansions*, §2, (2.4), use a semisimple part together
with a unipotent class at the places of $S$. This module isolates the
passage between the two indexing conventions at a fixed rational lift $s$.

`InvariantTerm.Rows.CoversUnipotent` asks that every rational unipotent
point of the chosen component of the descendant be conjugate over $F_S$
to some row point. It allows several rows in a class. This hypothesis
involves all rational unipotent points, including those for which no
outside-level condition has been supplied.

`complete_of_factorization` assumes this coverage, the rational component
comparison, and a factorization of each rational pair through the global
descendant. Write the pair as $s\iota(u)$. A conjugator taking $u$ to the
row point at $S$ maps into the neutral centralizer by `inNeutral_iff`.
Localization commutes with $\iota$, so this image conjugates the two
unipotent factors of the ambient pairs. The rational conjugator can be
chosen to be the identity. This proves `Rows.Complete` even without using
the outside-level test on the pair.
