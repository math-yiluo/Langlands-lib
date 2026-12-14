# Affine reconstruction by primitive Witt covectors

`primitiveAffinePointReconstruction` proves `PrimitiveAffinePointReconstructionStatement` for every perfect field $k$ of prime characteristic $p$. For a finite commutative group scheme $T$ killed by a power of $p$, let $A$ be its coordinate algebra and $M$ its primitive Witt covectors. For each commutative $k$-algebra $B$ of characteristic $p$, every Witt-linear map $g$ from $M$ to the full covectors in $B$ commuting with Frobenius and Verschiebung is evaluation at a unique algebra map $A\to B$.

## Descent

Suppose reconstruction holds for the pullback of $T$ to a perfect extension $K/k$. Any $k$-algebra map $B\to R$ into a test algebra carrying a compatible $K$-algebra structure transports $g$ by applying the map to entries. This still commutes with both operators. `existsUnique_of_extensionTest` supplies a unique $k$-algebra map $A\to R$ inducing the transported action, via the primitive base change equivalence and the tensor product adjunction.

Take $R=B\otimes_k K$, faithfully flat over $B$, and call the resulting map $f$. Give $R\otimes_B R$ its $K$-algebra structure through the first factor. Both composites of $f$ with the two inclusions into this tensor product realize the same transported action, because the two inclusions agree on $B$. Uniqueness for this test algebra gives equality of the composites as $k$-algebra maps. This use of uniqueness only requires a single compatible $K$-algebra structure on the overlap.

By `Full.tmul_one_eq_one_tmul_iff` every value of $f$ lies in the image of $B$. Inverting the injection onto this image yields an algebra map $A\to B$. Injectivity on full covectors proves the required evaluation formula. Any two solutions agree after extension to $R$ by uniqueness there, hence agree in $B$.

## Passage to the algebraic closure

Apply descent to $K=\bar k$. Reconstruction there is `hasAffinePointReconstruction_of_isAlgClosed` in `DieudonneCovectorClosedField`. That result uses finite length of the primitive module, the Artin–Hasse correspondence for group-like elements, and reconstruction for the convolution complement with nil dual augmentation ideal, as combined in `DieudonneCovectorSplitReconstruction`.
