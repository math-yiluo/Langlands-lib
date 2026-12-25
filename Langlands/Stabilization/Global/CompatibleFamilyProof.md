# Proof of the projection criterion

`familyProjection` proves [FamilyProjectionStatement](CompatibleFamily.md) for the common-source description of Arthur (3.4.11), pp. 150–151, and the elliptic coordinates of Mok §4.3, p. 95. It keeps the two orbital maps in their given common normalization. The argument is elementary linear algebra and uses only the definitions in [CompatibleFamily](CompatibleFamily.md).

## Matching families

Fix a source `f`. By `HasTransfers`, choose for every index `e` a symmetric test whose `imageAt e` equals `transfer e f`, and replace it by zero wherever `transfer e f = 0`. The resulting function still matches `f` at every index. Its support lies in `{e | transfer e f ≠ 0}`, which is finite by `FiniteImages`. So it lies in `compatible` and is a family matching `f`. This is the first conclusion.

## Surjectivity at one index

Suppose `member e` is onto, and let `g` be a symmetric test at `e`. Then `g` is the `e`-entry of some family. The common source `f` of that family satisfies `transfer e f = imageAt e g`. Hence the image of `g` lies in the range of `transfer e`, which is `Lifts e`.

Conversely, assume `Lifts e` and let `g` be a symmetric test at `e`. Choose a source `f` with `transfer e f = imageAt e g`. Complete `f` to a family `X` by the first step, and replace the entry of `X` at `e` by `g` (`Function.update`). The new function still matches `f`: at `e` by the choice of `f`, elsewhere because the entries of `X` are unchanged. Its support is contained in the support of `X` together with `e`, hence is finite. So it is a family whose `e`-entry is `g`.

## The spectral side

`SpectralSide.Embeds` states that `B.member` is onto. The bijections `b : B.Fam ≃ A.Fam` and `c : C.H ≃ A.Test e` satisfy `c (B.member X) = A.member e (b X)`. Hence `B.member` is onto exactly when `A.member e` is onto. A preimage under one map is carried by `b` or by its inverse to a preimage under the other, using that `c` is a bijection. With the previous step this gives `B.Embeds ↔ A.Lifts e`. The pieces of the spectral side are not used.
