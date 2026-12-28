# Fibres of the rational centralizer action

Let $T$ be a commutative group with the data of `CentralizerQuotient`,
including the subgroups $R,K$ and multiplicity set $B$. An `OrbitTable`
for a $T$-set $X$ specifies representatives $x_{i,z}$ of the $T$-orbits,
indexed without repetition by $i\in I$ and $z\in B$. Their stabilizers
$L_i$ are required to be subgroups of finite index in $K$, independent of
$z$. The construction is intended for a degree-zero centralizer acting at
fixed truncation indices.

For finite $I$, `OrbitTable.fibres` makes the action groupoid of $R$ on $X$
a `PointFibres` over $I$. Its objects can be infinite in number. Above $i$,
the set of isomorphism classes is parametrized by

$$
 B\times T/(R L_i).
$$

Indeed, separation of the $T$-orbits first recovers $i,z$. Two translates
$a x_{i,z}$ and $b x_{i,z}$ are in the same rational orbit precisely when
$a^{-1}b\in R L_i$. This proves injectivity of the parametrization, and
coverage of $X$ gives surjectivity by choosing a class representative of
each translating element. Commutativity makes the stabilizer at every such
translate equal to $L_i$. The proof identifies its endomorphisms in the
rational action groupoid with $R\cap L_i$.

The finiteness result of `CentralizerClassMass` applies to both the class
set and the automorphisms. Summing their reciprocal orders and applying
`refined_factor` gives `OrbitTable.mass` in the form

$$
 \sum_{[x]\text{ above }i} \frac{1}{|\operatorname{Aut}(x)|}
 = |B|\frac{[T:R L_i]}{|R\cap L_i|} = c[K:L_i],
$$

where $c$ is `CentralizerQuotient.factor`.
