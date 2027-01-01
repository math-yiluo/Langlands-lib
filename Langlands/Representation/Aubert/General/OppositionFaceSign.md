# Orientation factors for opposition

`Langlands.Aubert.CutComplex.OppositionFaceSignStatement` concerns a finite
Coxeter system on an ordered finite label set $B$. Write $I^*$ for
`associatedSubset cs I` and $I^c$ for the complement in $B$. Subsets such as
$I$ are retained labels. The complex uses their complements.

The assertion asks for a single nonvanishing complex function $\rho$ on
subsets, equal to one when exactly one label is omitted. Let $I=K\setminus
\{a\}$ with $a\in K$. Suppose an embedding $e$ of another ordered finite set
and a label $b$ there satisfy

$$
\operatorname{face}_e(\varnothing)=(K^*)^c,\qquad
\operatorname{face}_e(\{b\})=(I^*)^c.
$$

Then the required identity is

$$
\operatorname{sign}(I^c,a)\,\rho(I)\,
\operatorname{faceSign}_e(\{b\})=\rho(K).
$$

This internal formulation comes from comparing the incoming differential
with the orientation of a face after opposition. The conventions are
`sign` in `SignedCutComplex` and `faceSign` and `faceSign_insert` in
`General.FaceOrientation`. The proposed factors are the face signs on
removed labels of the ambient opposition permutation. Its action on subsets
is suggested by `associatedSubset_mono` in `General.FaceLongest` and
`associatedSubset_involutive` in `Langlands.Group.RelativeWeylAssociatedSubsetEquiv`.
Only the two displayed face conditions are required of the inner embedding.
