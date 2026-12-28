# Weil representatives for a selection of Galois orbits

`SignedChoicesStatement` asserts that every selection of one Galois orbit from each pair of opposites in [RestrictedRoots](RestrictedRoots.md) admits Langlands–Shelstad choices using exactly the representatives of the selected orbits, provided the Weil and Galois orbits agree on the roots. The first representative for the positive stabilizer may always be taken to be the identity.

For a group $W$ mapping to $\operatorname{Gal}(K/F)$ by $q$, assume that for every root $x$ and every $\sigma$ there is a $w$ with $q(w)x=\sigma x$. This is an orbit condition on $q$. A selection includes every orbit fixed by negation. `selectedReps` takes the image of the selected orbits under `rep`, using the same elements as the second factor. The assertion provides [choices](ScaledCochain.md) with this image as $\Lambda$. Thus every root is $\pm q(w)x$ for exactly one $x\in\Lambda$. For each such $x$ the choices include a finite right transversal for $W_{\pm x}$ in $W$ and a right transversal $\{1,v_1(x)\}$ for $W_{+x}$ in $W_{\pm x}$. The latter set has a single element when $x$ cannot be reversed.

This aligns the indexing in the product over signed Galois orbits with the orbit cochains in the change of χ-data. The existence of finite transversals uses finiteness of the root set.

## Sources

- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §2.5, choices of orbits and coset representatives in the cochain construction.
- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.6 pp. 48–49, grouping the terms in change (4.6.3).
