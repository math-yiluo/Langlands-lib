# The unit quotient detected by lines

For the determinant characters in the endoscopic comparisons of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §§1.5–1.6, the catalogue has an abstract group $U$ of units. This calculation identifies the quotient of $U$ detected by blocks of size one. It uses the [bounded character coverage](ProperLineCoverage.md) and [Weil quotient tests](ProperUnitCharacters.md).

Write $q:V\to U$ for a homomorphism and $j:W_F\simeq V$ for a topological group isomorphism. Write $r:W_F\to F^\times$ for the map belonging to a reciprocity candidate. `lineMap` evaluates all singleton determinants of size one and `lineKernel` is its kernel $N$. This is a normal subgroup even for noncommutative $U$.

Assume `LineDeterminants`, the comparison of the singleton determinants along $q$ with the Weil determinants of their representatives in degree one, and `BoundedLines`, coverage of bounded continuous characters of $V$ by these representatives. Then

$$
 q(jz)\in N\quad\Longleftrightarrow\quad r(z)=1.
$$

Indeed, each of the line determinants factors through $U/N$, is continuous after pullback and the resulting family separates the identity there. Every finite-image continuous character of $V$ occurs in this family after pullback, by compactness of the closure of a finite set. This gives `LineDeterminants.tests` for the composite into $U/N$. Pull the tests along $j$ and apply `CharacterTests.kernel` to get the displayed equivalence.

If $q$ is surjective, `image` identifies $N$ with $(q\circ j)(\ker r)$. The two surjections with this common kernel on the Weil group give the unique group isomorphism $U/N\simeq F^\times$ taking the class of $q(jz)$ to $r(z)$, by `quotient`. The theorem `trivial` shows that every character of $U$ with continuous pullback to $V$ kills $N$. Its pullback to $W_F$ comes from the corresponding field character by rank-one reciprocity.

Finally assume that every permitted catalogue character has continuous pullback. By `LineDeterminants.existsUnique_iff`, there is a unique unit chart realizing $q\circ j$ exactly when $q$ is surjective and $N$ is trivial. Necessity follows by lifting any element of $N$ to $W_F$ and using equality of the kernels. Conversely, triviality of $N$ turns the displayed equivalence into the kernel equality for the original map. The result does not require comparison of higher-dimensional determinants.
