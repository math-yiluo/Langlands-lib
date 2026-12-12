# Joint chamber fibers on a regular complementary slice

`chamberFaceJointSlice` adds the complementary offset to the joint central and active direction.

Fix strictly negative complementary simple-root logarithmic coordinates and a
pair of compact factors. The chamber expansion then gives an absolutely
convergent polynomial series on a product of half-lines in the central and
active coordinates. The theorem `ParabolicPair.exists_chamberFaceJointFiberSums`
groups this series by joint frequency. Each polynomial has degree bounded by
the chamber degree and vanishes off the image of the chamber exponents. Each
joint term is the exact sum over its chamber fiber at every real central and
active coordinate.

Suppose a second polynomial series in the active coordinates represents the
same function for every fixed central coordinate on the chosen slice. Its
active exponents have a finite cover by integer shifts, and its degrees are
uniformly bounded. The active comparison identifies each term with the
corresponding chamber fiber. The joint frequency projects to the active
frequency, so the active fiber splits by the finitely many central frequencies.
Factoring out its nonzero active exponential gives a finite central
exponential polynomial representation of the active polynomial evaluation.

The argument is derived from the chamber-to-face regrouping in Casselman and
Miličić, *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Mathematical Journal 49 (1982), §6.
