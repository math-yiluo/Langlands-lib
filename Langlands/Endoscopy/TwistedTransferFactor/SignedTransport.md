# Transport of χ-data through a signed injection

`SignedTransportStatement` transports root-field and Weil-group χ-data, and the choices for the Langlands–Shelstad cochain, from a finite root set to the image of a [signed equivariant injection](NormIndices.md) on the positive support of a multiplicity function.

Let $R$ be the source root set, $m$ the multiplicity function, and $f$ the injection on $A=\{x\in R:m(x)>0\}$. Write $I=f(A)$. Both $A$ and $I$ are stable under Galois action and negation. `indexBack` is an inverse $b$ on $I$ with arbitrary values elsewhere. For $x\in A$, the units of the root and pair fields of $f(x)$ agree with those for $x$. The corresponding stabilizers in any group $W$ mapping to the Galois group are also equal.

The [field characters](../TransferFactor/Toral.md) or [Weil characters](../TransferFactor/ChiEmbedding.md) on $I$ are given by $\chi\circ b$. This statement concerns the algebraic conditions on both families. For a choice of representatives $\Lambda$ of signed $W$-orbits in $R$, the new representatives are $f(\Lambda\cap A)$. The coset representatives $S,v_0,v_1$ are reused by composition with $b$.

This is the transport needed when the two systems in KS §4.6 are indexed by indivisible restricted roots with possibly different positive supports. Stability makes $A$ a union of signed orbits, and injectivity together with the two equivariances detects the two stabilizer conditions exactly. No surjectivity assumption on the map from $W$ is needed.

## Sources

- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §2.5 for the root fields, χ-data and the two choices of coset representatives.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 (1.3.10) p. 16 and §4.6 pp. 48–49, change (4.6.3).
