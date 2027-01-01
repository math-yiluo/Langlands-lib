# Affine tests for realized perverse sheaves

`DetectsHeart` states the degree-zero compact support criterion `DetectsUpper` for the Weil realizations of objects of the middle perverse heart. `LineStep` is the relative line implication needed in the dimension induction. It assumes the criterion on a base and on its scalar extensions by finite fields and asks for it on the product with the affine line. Cartesian squares permit any choice of the products. All objects are viewed over the original finite field.

On a finite scheme, `affineRealized` gives ordinary direct image vanishing in positive degrees and compact direct image vanishing in negative degrees. Properness identifies these direct images, so `detectsUpperOfFinite` applies. For closed embeddings the direct image preserves the heart by `closedImage`. The realization comparison and properness then let `detectsUpperOfFinitePush` reflect detection to the source. Finally, `heart_pull_etale` and the realization comparison for inverse image put the restrictions to affine opens in the scope of the affine hypothesis. `detectsUpperOfAffineOpens` gives the criterion on the whole scheme.

These are reductions for the compact support analogue of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), §5.2. This module does not establish the relative line implication.
