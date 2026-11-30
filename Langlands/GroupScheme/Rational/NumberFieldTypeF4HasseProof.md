# The Hasse kernel for groups of type `F₄` over number fields

`Langlands.GroupScheme.numberFieldTypeF4Hasse` proves
`Langlands.GroupScheme.NumberFieldTypeF4HasseStatement.{u}`. Let `G` be an
affine, locally finite-type, simply connected, absolutely almost-simple
group over a number field `F`, with Tits index data whose absolute Cartan
matrix is numbered by `CartanMatrix.F₄`. For a finite Galois extension
`L/F`, a cocycle of `G` on the cover `Spec L → Spec F` is a coboundary on
that cover if it becomes trivial on the full pulled-back cover at every
completion of `F`.

The proof applies `numberFieldTypeF4Hasse_of_longRoot_quadratic` to four
theorems of the Library: `numberFieldQuaternionicSpinHasse`,
`numberFieldTrialitarianTypeDHasse`, `typeF4LongRootSubgroup` and
`numberFieldQuadraticToralReduction`.

`typeF4LongRootSubgroup` puts each maximal torus in a simply connected
subgroup of type `D₄`. The reduction obtains the classical `D₄` kernel
from `numberFieldQuaternionicSpinHasse` and uses
`numberFieldTrialitarianTypeDHasse` for the trialitarian `D₄` forms. Over
totally complex fields it uses vanishing for the quasi-split form and
passage to inner forms via the trivial centre. Over a field with real
places it first trivializes the cocycle after adjoining a square root of
`−1`. It descends to that quadratic cover and uses
`numberFieldQuadraticToralReduction` to find a torus cocycle trivial at
every real place. Local vanishing at the finite places and triviality at
the complex places allow the `D₄` Hasse kernel to be applied to the image
in the subgroup.

The reduction through the long-root subgroup follows Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed
p. 371, with the real-place argument based on Lemma 6.28 on printed
pp. 369–370.
