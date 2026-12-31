# Folding the roots by orthogonal projection

`fixedApartmentRoots` proves `FixedApartmentRootsStatement`. Write $S=p(R)$.
The nonvanishing hypothesis gives $0\notin S$ directly. It remains to prove
reflection stability and integrality of the Cartan coefficients.

First let $r\in S$ with $2r\notin S$ and let $F$ be its fiber in $R$.
Distinct $a,b\in F$ are orthogonal. A positive inner product would make
$a-b$ a root projecting to zero. A negative inner product would make $a+b$
a root projecting to $2r$, by the same difference lemma applied to $a,-b$.
Here $a=-b$ is impossible because $r\ne0$.

Adjointness and the isometry property give $pσ=p$. Hence $σ$ permutes $F$,
so its sum is fixed. Projecting the sum and using $pi=1$ gives
$\sum_{a\in F}a=i(|F|r)$. Pairing first with $a\in F$ and then with $x\in R$
shows that $\langle a,a\rangle=|F|\langle r,r\rangle$ and
$$
\sum_{a\in F}\frac{2\langle x,a\rangle}{\langle a,a\rangle}
=\frac{2\langle px,r\rangle}{\langle r,r\rangle}.
$$
The left side is integral. By induction over the mutually orthogonal roots
of $F$, each successive reflection leaves the later coefficients unchanged.
Projecting their product applied to $x$ therefore gives the reflection of
$px$ in $r^\perp$ and belongs to $S$.

For arbitrary $r\in S$, choose $nr$ of largest norm among the natural
multiples of $r$ in $S$. It is nonzero and its double is absent. The reflection
in $(nr)^\perp$ is the same as that in $r^\perp$, and the coefficient for
$r$ is $n$ times the integral coefficient for $nr$. This proves both claims
without requiring reduced roots.
