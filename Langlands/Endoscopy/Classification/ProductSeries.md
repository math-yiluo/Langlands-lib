# The connected product comparison from a series of discrete copies

This is a summation lemma for `ProductData` in `ProjectedProducts`. It is derived from the shape of the shifted series in `LateStableEvaluationStatement` and the finite row sum in `DiscreteProducts`.

For a connected component class $y$, `transferTerm` multiplies the distinguished GL evaluation at $y$, the auxiliary trace sum at the localization of $z+y$, and the supplementary packet factors at the chosen lift of $y$. Here $z$ is the Arthur class. The global sign is separate. For any common scale $b$, `shift` proves

$$
\frac{d}{|H|}\sum_{y\in H}\epsilon(y)b\,T(z+y)
=b\frac{d}{|H|}\sum_{y\in H}\epsilon(z+y)T(y),
$$

where $H$ is the connected subgroup, $d$ the orbit count and $T$ the transfer term. Reindex by addition of $z$ in $H$, using $z+z=0$. The right side is the scaled `cosetValue` at zero with the coefficient of `ProductData`.

`FibreRows` assigns every row $k$ to an isotypic part $p(k)$ in a possibly infinite index type. Its weight must be $m_{p(k)}n_k$, where $m_i$ is the multiplicity of a part and $n_k$ is a natural number. `traceTerm` is the product of ordinary traces in a row. At a fixed triple of tests, `Expands` requires the character of one copy of part $i$ to equal the sum of $n_k$ times these traces over rows with parent $i$, multiplied by $b$ and `componentFactor`. In particular, a part with no rows has zero character on this test.

`FibreRows.hasSum` sums the contributions by writing one series supported at $p(k)$ for each row and adding finitely many such series. `FibreRows.connected` uses uniqueness of the sum against the shifted transfer series, applies `shift`, then cancels the nonzero common scale. This gives the connected comparison at the specified tests. The finite expansion of the individual characters and the shifted transfer evaluation are hypotheses.
