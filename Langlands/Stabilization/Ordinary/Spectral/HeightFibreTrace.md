# The trace on a fibre of the full level test

This is an ordinary disintegration lemma for the comparison of level
characters in Arthur, *A stable trace formula I*, §3, pp. 38–39 and §6,
pp. 88–89, (6.6). The height used here is that of the argument of the
full compactly supported test before central projection. In a triple
convolution the middle variable can have a different height.

`fibreMeasure` pushes product Haar on the local kernels to the translated
fibre in the level domain. A closed embedding makes this measure finite
on compact sets. Representatives at the same height differ by a product
translation, hence give the same measure. Each local compact subgroup
is in the kernel of its height contribution, so `left_fibre` gives
invariance under the product compact subgroup.

`fibreTrace` is the operator trace obtained by integrating the test against
this measure in the unitary class. It depends only on the height of the
representative. For a left compact-finite test and an admissible action
from a realized kernel family, `common_trace` represents all the fibre
traces and the Haar trace by integrals of a single continuous compactly
supported function. Pulling it back along the measured height section
and applying Fubini proves integrability and `disintegrate`.

For `trace_pair`, the initial factor has finite left translates, and
convolving on the right twice preserves this property. The projected
level action agrees with the integrated action on the full convolution.
With traceability, integrating its fibre traces therefore computes the
ordinary character on the projected pair. The measure formula for the
section is an explicit input. No endoscopic matching is assumed.
