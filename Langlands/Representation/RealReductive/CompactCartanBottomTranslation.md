# The bottom compact highest weight in the translation space

`RealReductiveGroup.compactCartanTranslationSpace` is the joint generalized
central eigenspace at the compact Cartan parameter \(\lambda\) in the tensor
product used for translation. For the shift by \(2\rho\), the regular first
factor has lowest compact highest weight \(\Lambda+2\rho\), and the finite
second factor has lowest weight \(-2\rho\), where
\(\Lambda=\lambda+\rho-2\rho_K\).

`RealReductiveGroup.bottomHighestWeightSpace_le_compactCartanTranslationSpace`
formalizes the Casimir comparison in Knapp, *Representation Theory of
Semisimple Groups* (1986), pp. 462–464. It assumes the first factor is
admissible, the two factors satisfy the Harish-Chandra compatibility
conditions, and the centre characters of the tensor product are represented
by positive-root shifts of an imaginary dominant \(\lambda\). It also
assumes the factor weight and Casimir data in
`CompactCartanShiftCasimir`. Admissibility and inner type give local
finiteness under the centre. The trace Casimir acts on the bottom compact
highest weight space by the scalar at \(\lambda\). This scalar separates
the target joint eigenspace from the nonempty positive-root shifts, so
the bottom space lies in the target generalized eigenspace.

`RealReductiveGroup.hasLowestCompactCartanHighestWeight_of_translation`
assumes that this bottom space is nonzero and is contained in the
translation space. Restricting the Lie action identifies the two bottom
highest weight spaces. The coefficient at the finite factor's lowest weight
embeds the former into the one-dimensional lowest compact highest weight
space of the first factor. Every compact highest weight of the translation
space is a compact highest weight of the ambient tensor and is therefore
the bottom weight plus a sum of positive roots.
