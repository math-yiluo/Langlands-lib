# Comparing the two lists of embeddings

`virtualWittOrbit` sets $n=p^r-1$. The residue field of the unramified extension has cardinality $p^r$. Lift a generator of its units to a root $a$ of $X^n-1$ by Hensel's lemma. The derivative is a unit at the residue root since $p$ does not divide $n$. Reduction shows that $a$ still has order $n$.

A primitive $n$th root in $k$ lifts by Teichmüller to a primitive root $z$ in $K$. The Witt coefficient formula gives $\sigma z=z^p$. Every primitive $n$th root in $K$ is a power of $z$, so it has $r$ distinct images under the first $r$ iterates of $\sigma$. For $r>1$ the exponents $1,p,\ldots,p^{r-1}$ are distinct and less than $n$. For $r=1$ the list has only one entry.

Embed $J$ into an algebraic closure of $K$. The intermediate field of elements mapping into $K$ contains $a$, since all $n$th roots of unity are powers of the image of $z$. Its embedding into $K$ gives at least $r$ embeddings by the preceding calculation. Its degree therefore equals $r$, and the inclusion into $J$ is surjective. This gives the desired embedding $f$. Both lists $\sigma^i f$ and $f\tau^i$ are injective, the latter by the order of $\tau$. Each exhausts the set of embeddings since its cardinality is bounded by the degree. Composing one enumeration with the inverse of the other gives the permutation.
