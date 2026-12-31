# Change of the splitting invariant at an infinite place

This is the sign-pairing version of the calculation in Langlands–Shelstad
(1987), Lemma 3.2.C. The argument uses [sign duality](ArchSignProperties.md) and the
algebraic change cocycle of [ADataChangeSplitting](ADataChangeSplitting.md).

For a symmetric orbit the proof realizes the coroot family by a morphism of
tori. In the non-norm case the signed cocycle gives a nonidentity class. Its
image under duality is nonzero, so the signed-orbit calculation identifies
its value. Naturality transports this calculation to the original torus.
The change class factors over symmetric orbits and one remaining part for
asymmetric roots whose class is trivial. The fixed character detects the
endoscopic roots, removing their contributions. Multiplication gives the
product of the characters of the ratios of the two sets of $a$-data.

Given witnesses for both sets of data, `arch_value` multiplies a representative of the original splitting class by
the change cocycle. Checking its defining equations with the new data and
pairing the product gives a new witness for $\Delta_I$ with multiplier
`aDataChangeFactor`.
