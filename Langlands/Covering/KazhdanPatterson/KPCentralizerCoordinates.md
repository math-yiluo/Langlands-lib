# Rational coordinates for a primary Levi unipotent orbit

This module gives the rational group and orbit calculation for the descent to the semisimple centralizer in Mezo, *Comparisons of general linear groups and their metaplectic coverings II*, §2 and Theorem A(ii). The ambient field has characteristic zero in the Levi calculation.

For a Levi element $x=(x_i)$, `KPCentralizerCoordinates` consists of relative matrix coordinates on the centralizer of the semisimple part $s_i$ in each block. `KPPrimaryLevi.coordinates` obtains such a family when all $x_i$ are primary. The relative matrix groups define an injective homomorphism

$$\prod_i \mathrm{GL}_{m_i}(E_i) \longrightarrow M(F),$$

where $M$ is the given Levi. Its range is precisely the centralizer in $M(F)$ of $(s_i)$. Indeed, in each block a matrix commuting with $s_i$ and its inverse both lift along the matrix algebra embedding. Their preimages must be mutual inverses by injectivity.

The unipotent part of $x$ belongs to the range by the Jordan factorization. The chosen preimage `unipotent` is unipotent in every block, since powers of the difference from the identity vanish if and only if they vanish after applying the embedding. The range calculation identifies the image of its conjugacy class with `KPLeviClass.unipotentOrbit` in both directions (`orbit_eq`).

If the orbit differs from the singleton identity, `exists_rank_gt_one` produces an index $i$ with $m_i>1$ and nonidentity unipotent coordinate. A one-dimensional unipotent is the identity by the ring equivalence between one-by-one matrices and the field.
