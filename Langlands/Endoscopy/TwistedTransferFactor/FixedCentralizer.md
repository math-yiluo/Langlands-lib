# The full twisted centralizer as a fixed subgroup of a maximal torus

`FixedCentralizerStatement` identifies the full twisted centralizer of a strongly regular element $p\alpha$ with the fixed subgroup of a maximal torus over the ground field. For a connected reductive group $G$ and a `RegularModel` of the element, a preserved enclosing torus exists. On each such torus the restriction of $\operatorname{Int}(p)\circ\alpha$ and the factorization of the centralizer inclusion are unique.

A [preserved enclosing torus](../SimultaneousTransfer/PreservedEnclosingTorus.md) consists of a maximal torus $j:T\to G$ over $F$ with the geometric data of a preserved Borel pair. Its geometric torus contains the fixed subgroup of the twisted adjoint action. For an automorphism $\beta$ of the group scheme $T$, `RestrictsAdjoint` means
$$j\circ\beta=\operatorname{Int}(p)\circ\alpha\circ j.$$
Writing $i:Z\to G$ for the [centralizer model](../SimultaneousTransfer/Source.md), the resulting $f:Z\to T$ satisfies $j\circ f=i$ and represents the functor of fixed points of $\beta$. This includes all components. Taking the identity component gives the torus used in the restriction of the twisting character. The result requires no bound on the outer order of $\alpha$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 45–46, proof of Lemma 4.4.C for the identification of the connected twisted centralizer with the connected fixed torus. The full functorial identification here follows from the geometric containment in `PreservedEnclosingTorus` by descent.
