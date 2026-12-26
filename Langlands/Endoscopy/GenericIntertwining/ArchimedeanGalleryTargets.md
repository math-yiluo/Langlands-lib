# Weyl targets for the Jacquet comparison along a gallery

This is a derived step in the archimedean reduction of AGIKMS, Theorem 1.8.1 and §§2.1–2.3. It connects the labeled operator calculation of [ArchimedeanGalleryJacquet](ArchimedeanGalleryJacquet.md) to the `JacquetComparison` of [ArchimedeanMinimalComparison](ArchimedeanMinimalComparison.md).

## Identifying the target

Write $a_i$ for the lift of a compact label $i$ of $S$. The ratio $w=a_j a_i^{-1}$ carries the inducing coefficient $a_i\sigma$ to $w(a_i\sigma)$, equal to $a_j\sigma$. At each target parameter `identify` exhibits this equality on induced spaces by leaving the underlying function unchanged. It intertwines translations and is surjective by the reverse identification. Pulling the family at $j$ back along this map gives `targetFamily`. The pullback preserves nonvanishing by surjectivity. It preserves the entire Jacquet property because neither the chamber integral nor the restriction of a flat section to the maximal compact subgroup changes.

At an imaginary parameter $t$, the normalized operator is regular by its normalization data. The parameter equality $w(a_i t)=a_j t$ and the pointwise formula for the ratio operator give `DirectionSystem.compares_iff`, identifying the labeled comparison with `ComparisonAt` at $a_i t$ for the original operator. Uniqueness of the entire Jacquet families allows one to use a `JacquetComparison` with any such families. Conversely a labeled comparison with everywhere nonzero entire families gives a `JacquetComparison`.

## Choosing representatives for each wall

`DirectionSystem.WallComparisons` requires one pair of labels realizing a Jacquet comparison with scalar $r(\alpha)$ for each oriented wall crossing $X\to Y$ of direction $\alpha$. The two labels must have the same positive systems as the two chambers, respectively. The cells, inducing form, character, parameter and operator system are fixed throughout.

Suppose $\sigma$ is unitary irreducible and labels in the same chamber have `TranslatedCells`, including the measure identification. `Compares.of_same` inserts the two changes of representative. Both compositions are reduced because the positive system stays constant at that end. `DirectionSystem.comp` therefore applies twice, and `same_jacquet` removes each translation without a scalar. `WallComparisons.jacquetComparison` now applies the gallery calculation to obtain the scalar
$$\prod_{\alpha\in C_i\setminus C_j}r(\alpha)$$
for the original ratio family from any $i$ to any $j$, where $C_i$ denotes the positive system at $i$. This includes the empty product.

`WallComparisons.minimal` supplies the required nonzero families using `GenericCell.family_of_minimal` for each label, assuming all the pairs minimal, the cells generic, the common continuous inducing form nonzero, and `CuspidalJacquetExistence`. The comparison still requires the operator system and the wall identities.
