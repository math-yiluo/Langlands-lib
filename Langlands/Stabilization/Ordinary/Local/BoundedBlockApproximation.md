# Bounded approximation for general linear blocks

The application is the step in Arthur, *A stable trace formula III. Proof of the main theorems*, §8, pp. 125–127, Lemma 8.2, after passing to a Levi subgroup of a general linear group over $E$. The local coordinates in this statement are the general linear blocks over $E$.

For a number field $E$, `BlockApproximation.LocalBlock S n` is the product of $\mathrm{GL}_n(E_v)$ over all archimedean places and the finite places in $S$. `diagonal` localizes a single rational matrix at these places. `integralAway S n U` consists of the rational matrices whose components at every finite $v$ outside $S\cup U$ belong to `FiniteAdelicGL.localIntegral E n v`. In particular the matrix and its inverse have integral entries there. This is a compact subgroup at each such $v$, so all integral powers stay in a compact set.

`BoundedBlockApproximationStatement` has two parts.

* For every $U$ containing all but finitely many places of prime absolute norm, the diagonal image of `integralAway S n U` is dense in `LocalBlock S n`.
* Suppose $E/F$ is Galois and $V$ is a finite set of finite places of $F$. Take $U$ to consist of the places above places outside $V$ which split completely in $E$. Let $O$ be open in a finite product of local blocks, of possibly different sizes. A complex function continuous on $O$ vanishes there if it vanishes on the rational tuples in $O$ integral in both directions off $S\cup U$.

For the application one takes $S$ over the specified finite places and $O$ the regular locus. The second assertion requires vanishing only for matrices in the stated integral subgroups. The first assertion is an arithmetic strengthening motivated by `BoundedApproximationStatement`. It is suited to products of diagonal matrices and transvections since the integral subgroups are closed under products. One can thus work directly on the general linear blocks without choosing a maximal torus for each point.

The open set is a parameter. This statement leaves the identification of the twisted Levi subset with block coordinates, the interpretation of regularity and boundedness under that identification, and the separate inner form case to the application.
