# Compact conjugation averages of local tests

`conjugateTest` is the linear action $T_y f(x)=f(y^{-1}xy)$ on the tests of one component at a finite place. These tests are locally constant, have compact support modulo the specified central group, and transform on the left by the inverse central character. Equip the points with the component topology and assume the group operations are continuous.

`CompactConjugationStatement` asserts the identity and product laws and local constancy of the map $y\mapsto T_y f$ with values in the test space viewed as discrete. For every compact subgroup $K$ the set of translates is finite. There exists a $K$-invariant test $b$ vanishing wherever every translate vanishes. For every complex linear map $q$ with $q(T_k f)=q(f)$ for all $k\in K$, one has $q(b)=q(f)$.

This is an elementary averaging step for the invariant distributions supported on conjugacy classes in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.1, pp. 119–120. It allows restriction to a compact subgroup orbit while retaining the invariant image of a test. This is useful in analyzing the local test space of the ordinary Shalika term in Arthur, *A stable trace formula III*, §3, pp. 30–31. The normalization preserves constant values on the orbit of the test. The statement involves no Haar measure or unitarity hypothesis.
