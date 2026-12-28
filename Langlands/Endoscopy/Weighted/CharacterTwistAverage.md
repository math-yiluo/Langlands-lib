# Character projections of Frobenius twist counts

This extends the finite averaging argument of `StableTwistAverage` to every character by applying `Langlands.Ngo.Counting.schemeTrace` and `schemeAverage`. It uses **geometric** Frobenius on points, as in `SchemeAverage`.

Let $G$ be a commutative group scheme of finite type over a finite field $k$, acting on a separated finite type $k$-scheme $X$. Write $c$ for the projection from $G(\bar k)$ to the geometric component group $B$ and $σ$ for geometric Frobenius. Fix a surjection $π:B\to S$ onto a finite abelian group with $πcσ=πc$, a section $s$ of $c$ on points, and a complex function $f$ on $S$. Assume the number of fixed points of $s(b)σ$ on $X(\bar k)$ is $f(π b)$ for every $b$. Choose an auxiliary prime $ℓ$ distinct from the characteristic and an identification $j$ of its algebraically closed coefficient field with the complex numbers.

For a complex additive character $ψ$ of $S$, `projectorCharacter` gives the character $κ$ of $B$ with $j(κ(b))=ψ(-π b)$. The minus sign is the one in `TwistAverage.coefficient`. The theorem `character` produces the restrictions of Frobenius to the $κc$ simultaneous eigenspaces of pullbacks on compactly supported cohomology. Their alternating trace, transported by $j$, is
$$
 |S|^{-1}\sum_{l\in S}ψ(-l)f(l).
$$
Indeed, Frobenius invariance allows `schemeTrace` to express this trace by a weighted groupoid cardinality times the rational neutral order. `schemeAverage` evaluates the same product by summing the weighted fixed-point counts over $B$ and dividing by $|B|$. The uniform average descends along $π$ by `quotient_character`, which applies the quotient average to the product of the weight and the count.

For `character_of_representatives`, suppose an isomorphism from the geometric Frobenius coinvariants of $G(\bar k)$ to $S$ is given. It suffices to know the counts at a single representative of each class. `classMap_fixed` follows since $p(σ p)^{-1}$ is a twist change, and `counts_of_representatives` of `FrobeniusTwistAverage` supplies the counts on any section. The formula concerns scheme fixed points and assumes the indicated action and indexing data.
