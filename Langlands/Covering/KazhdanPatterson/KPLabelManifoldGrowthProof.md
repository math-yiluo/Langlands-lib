# Evaluation of joint level convolutions

`kpLabelManifoldGrowth` uses `kpTrace_openPosMeasure` to get full support
of the quotient measure. Apply the countable bounds argument to the map
from the joint fixed space into the quotient $L^2$, obtained by integrating
on the label space and composing with the inclusion.

The auxiliary lemma `evaluation_growth` takes the inclusion to be any
bounded linear map. Compact support of the test and continuity of the
orbit imply integrability, so the inclusion passes through the Bochner
integral. This gives the form of the convolution in the growth assumption.
`hasCountableL2Bounds_of_growth` and `HasCountableL2Bounds.isHilbertSchmidt`
then give Hilbert–Schmidt smoothing on the fixed subspace. Finally
`IsHilbertSchmidt.evaluationOn` extends evaluations to the whole label
space using orthogonal projection. For a joint fixed vector, applying
subtype coercion to its fixed equations gives the required ambient
equations for the restricted translations.
