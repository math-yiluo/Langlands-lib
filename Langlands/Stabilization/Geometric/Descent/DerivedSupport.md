# Derived support in the stable unipotent basis

Arthur, *A stable trace formula II. Global descent formulas*, §1, p. 17, uses support on the derived labels before changing the central character in §2. This module gives a sufficient local criterion for that support, using the inverse change of basis of *A stable trace formula I*, §5, (5.4)–(5.5), as implemented in the §7 coefficient recursion.

## Local conditions

`DerivedBasis` uses the subspace obtained by dual restriction of the fixed distributions on the derived group. It assumes this subspace is unipotent, contains the unipotent orbital basis vectors, and satisfies an adaptation condition. For each derived vector in the identity part, its expansion in the extended basis belongs to the span of the nonstable vectors and the stable vectors in the derived image. This is an explicit compatibility requirement on the extended basis, beyond the choice of a basis of the stable subspace. `labels` selects those stable unipotent vectors lying in the image.

`DerivedSystem` makes these choices on the quasi-split settings. For a proper auxiliary pair with stable unipotent target, it requires the source index to be unipotent and requires transfer to carry a derived source label to a derived target label. These hypotheses on the local transfers are used only on such targets. They are sufficient conditions and their verification for specific auxiliary data is separate.

## Calculation

For an invariant elliptic coefficient supported in the unipotent part, `EllipticInputs` puts a nonzero coefficient on an orbital vector. It is therefore in the derived image. `inverse_zero` applies the basis span criterion to show that this vector has zero inverse transfer coefficient at any stable unipotent index outside `labels`.

`stable_zero` expands the residual coordinate as the inverse transform of the invariant coefficients minus the proper sum. The first sum vanishes by the preceding observation. Only terms mapping to the given index survive the coordinate projection in the proper sum. `DerivedSystem.support` eliminates these remaining terms by induction in the resolved system. For an inadmissible auxiliary index the lower coefficient is zero by the §7 convention. Otherwise its stable label lies outside the derived subset by transfer compatibility, and the smaller rank gives the required vanishing. The proof retains the entire extended basis for inversion and uses no instance of Global Theorem 1.
