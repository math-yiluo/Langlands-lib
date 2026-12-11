# Central values of a finite sum of twisted Verma traces

The graded Verma trace has values in the image of the augmentation
localization. The localized word polynomial gives a preimage on every Cartan
word, and twisted cyclicity extends this property to the whole enveloping
algebra. Injectivity of Hahn evaluation gives a linear lift to the
localization. Complex augmentation of that lift is `specializedVermaTrace`.
It has the Cartan word values and central scalars described in
`CartanVermaSpecialization`.

Two complex twisted traces that agree on all Cartan words agree on the
enveloping algebra. Indeed, the paired trace has its values in the
diagonal copy of the scalars by the range criterion of
`TwistedEnvelopingTrace`. Every word in the fixed letters is a Cartan word.
Thus a finite expansion of the Cartan word values gives the corresponding
linear combination of specialized Verma traces. At any central element,
each term is the empty-word value of its trace multiplied by the Verma
central scalar.
