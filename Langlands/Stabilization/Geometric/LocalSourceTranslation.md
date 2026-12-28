# Projected height and central translation

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29, takes values on the local Levi in orbital spaces of inverse
central character. This module derives that character law for the regular
values of a weighted integral from its translation law on compact tests.

`Inclusion G C L` identifies the specified central points of the Levi
with their images in the ambient centre and requires equality of the
characters there. `inputAt` takes the compact class of a central character
test at the height of the image of the Levi point. `inputAt_eq` identifies
this height with the affine projection `leviHeight` applied to the height
of its semisimple parameter, by `leviHeight_point` and `SourceHeight.factors`.

Left multiplication by a specified central point preserves the common
regular locus. Indeed the image in the ambient group is multiplied by the
image of the central point, so one can translate its regular model. Pulling
back the slice at this new point multiplies the old slice by the inverse
character. The proof uses cancellation of the common shift in the two
heights compared by the indicator and the character law of the original
test. Passing to compact orbital classes gives `input_translate`.

`Covariant` asks that shifting the argument of the compact weighted
integral have the effect of pulling back its compact test. This is an
input on the measured integral. It is closed under subtraction, in
particular for the endoscopic minus ordinary difference. `regular_data`
combines it with `input_translate` and linearity to give the required law
on the central character tests.
