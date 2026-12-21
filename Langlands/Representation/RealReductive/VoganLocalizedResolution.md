# Injective resolutions with an invertible weight operator

Let `D` be a `WeightDenominator` on a Harish-Chandra pair and suppose the action of its Lie element $Y$ on $X$ is bijective. The complex `D.resolution X hX` is an injective resolution of $X$ (`isInjectiveResolution`) on each of whose terms $Y$ still acts bijectively (`resolution_bijective`).

This is an internal construction using `fractionCofree` from `VoganLocalizedInjective`. Given an intertwiner $f:S\to T$ with $Y$ invertible on both modules, take the vector space $E=T/\operatorname{im} f$. The maps $t\mapsto [Y^{-n}t]$ satisfy the compatibility relation for the localized cofree module on $E$, giving the next intertwiner out of $T$. Since $Y$ acts surjectively on $S$, the image of $f$ is stable under $Y^{-1}$ on $T$. Thus every coefficient vanishes on that image, and uniqueness of cofree lifts gives zero composite. Conversely the zeroth coefficient detects the class of $t$ in $E$, giving equality of the kernel with the image.

Iterating this step from the zero map $X\to X$ gives the augmentation and successive differentials. The first kernel is zero. All targets after the initial arrow are localized cofree modules, so they are injective and have bijective $Y$-action.
