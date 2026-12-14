# Realizing two-block scalar differences by height translations

Fix two blocks of local parameters $a_j$ and write $u_j$ for the coordinate of `twoBlockDirection` on the block containing $j$. For an index $i$ and a subset $S$ of $i$ entries define
$$
y_S=(\log q)\sum_{j\in S}u_j,\qquad
w_S=(\sqrt{q_K})^{i(n-i)}\prod_{j\in S}a_j,
$$
where $q_K$ is the residue cardinality used by `standardHeckeScalar`, $n$ is the total rank and $q$ is the base of the twists. `twoBlockSubsetHeight` expresses $y_S$ as a one-coordinate real height. `twoBlockSubsetWeight` is $w_S$.

## Derivation

`standardHeckeScalar_twoBlockLineEigenvalues` expands the scalar as $\sum_{|S|=i} w_S\exp(-z y_S)$. The proof expands the product of linear factors of the Euler polynomial over subsets, retaining those of cardinality $i$ after coefficient extraction. The signs cancel in `elementaryCoefficient`. The exponential factors combine by addition of exponents. This is the subset expansion used for tuples in `Langlands.Representation.Unramified.PrincipalSeriesHecke`, here with the dependent index set of entries in the two blocks.

For the prescribed eigenvalue $\lambda_i(A)$, `twoBlockHeckeProfile` sends $f$ to
$$x\longmapsto \sum_{|S|=i}w_S f(x-y_S)-\lambda_i(A)f(x).$$
This finite combination preserves smoothness and compact support. With the negative phase in `compactHeightLaplace`, translating by $y_S$ multiplies the transform by $\exp(-z y_S)$ by translation invariance of Lebesgue measure. Compact support and continuity give integrability for each term. Thus `compactHeightLaplace_twoBlockHeckeProfile` proves multiplication by `twoBlockHeckeDifference` for every complex $z$. This realizes the scalar multiplier on profiles. Identification of the resulting wave packets with an operator action on an automorphic space requires a separate argument.
