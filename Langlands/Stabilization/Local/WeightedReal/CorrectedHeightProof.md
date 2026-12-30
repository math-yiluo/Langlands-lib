# Computing the original weight from translated heights

`correctedHeight` proves `CorrectedHeightStatement`.

First, for a height family known to be a smooth family, translating all its heights by a fixed vector $z$ preserves this property. The constant array with value $z$ is orthogonal and the translated exponential family is the product. The chamber sum acquires a single factor $\exp(-i\Lambda(z))$ by `cM_heightFamily_shift`. This tends to one, so the regular limit and the spectral value are unchanged. The argument does not require positivity of the corrected heights.

On expanding `correctedHeight`, linearity of the spectral parameter and the exponential addition formula give exactly the product of the original root family and `heightFamilyAt`. Apply `realLeviCorrection` at the Levi of the empty face for the root family's smoothness and wall compatibility. The positive orthogonal heights of the real parabolic coordinates give the other family. Restrict their product to $Q\cup S$ and apply the face assertion of `correctionProduct` to identify its value with `arthurFaceWeight`.

The translation result now allows any common $z$. The translated family on $t\Lambda$ has chamber slopes $-i\Lambda(h_S)$, so `logarithmicWeight` gives the claimed formula.
