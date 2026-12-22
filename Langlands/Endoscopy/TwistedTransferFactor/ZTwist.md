# Changing the embedding of a z-pair

`ZTwistStatement` classifies the embeddings of a fixed z-pair realization once one embedding is given. Any two differ by a unique continuous Weil cocycle in the new centre. Conversely each such cocycle gives a unique new embedding. The parameter of the auxiliary character changes by the restriction of that cocycle to the dual of the central kernel.

## The comparison

Keep the z-extension, matrix realizations, inclusion $i$ and splitting fixed, with the closedness and Galois compatibility of [ZParameterStatement](ZParameter.md). Write $p$ for the projection of the endoscopic extension and $j$ for the inclusion of $Z(\widehat H_1)$. If $f$ is one of the [z-pair homomorphisms](ZPairMatrix.md), the condition `IsTwist f g ν` means

$$
  g(x) = j(\nu(p(x))) f(x) \qquad (x\in\mathcal H).
$$

For each $g$ the statement first asserts unique existence of a function $\nu$ with this property. It then asserts that this function is continuous, satisfies the cocycle identity for the dual Galois action on $Z(\widehat H_1)$ and gives

$$
  b_g = (r\circ\nu)b_f,
$$

where $r$ is the restriction in [ZCentreExact](ZCentreExact.md). Finally, every continuous cocycle gives a unique $g$ by the displayed multiplication. These assertions concern actual embeddings and cocycles before passage to conjugacy or cohomology. They do not require changing the underlying z-extension.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 20–23, comparison by central cocycles for splittings, Lemma 2.2.A and the parameter after the lemma. The comparison here for embeddings into the larger dual group follows from generation by the old group and the new centre.
