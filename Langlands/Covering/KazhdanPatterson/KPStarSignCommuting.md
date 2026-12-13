# Local constancy of the star sign along the regular centralizer

`KPStarSignCommutingStatement` concerns a characteristic-zero nonarchimedean local field and a matrix $x$ in $GL_r$ with regular semisimple $x^n$ for a positive even integer $n$. If $y_i$ tends to $x$ along a filter and each $y_i$ is regular semisimple and commutes with $x$, then eventually `kpStarSign` has the same value at $y_i$ and $x$. No commutation hypothesis between different members of the family is needed.

## Proof

`kpRegular_of_regular_pow` gives regularity of $x$. By `regularMatrixCentralizerAlgebra`, evaluation identifies each of the characteristic-polynomial quotient algebras with the corresponding matrix centralizer. Since the generators commute, each is in the other's algebra. The algebras therefore have the same image, giving `exists_kpCommutingRootEquiv`.

For each monic irreducible factor of the characteristic polynomial of $x$, the proof of `kpStarSignCommuting` fixes its root field. It takes a linear left inverse to evaluation at $x$ and composes it with projection to that field. This linear map on matrices is continuous, so the images of $y_i$ converge to the distinguished root. The characteristic coefficients also converge. `kpStarSignNonvanishing` ensures both limiting entries are nonzero. `kpStarFactorStability` now gives stability for all corresponding factors, simultaneously for the finitely many original factors. `kpStarFactorTransport` equates the products. The final symbol involving the root-sum discriminant stabilizes by continuity of that determinant and local constancy of the quadratic symbol at nonzero arguments.
