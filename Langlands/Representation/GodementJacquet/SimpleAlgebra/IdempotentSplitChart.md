# Splitting charts adapted to an idempotent

`IdempotentSplitChart` records a matrix chart for an algebra after field extension, together with compatible charts for both diagonal corner algebras and the upper corner as a vector space. A chart carries the idempotent to `diag(1,0)` and the three inclusions to the corresponding matrix-block inclusions. The dimension in the ambient chart gives the sum of the block sizes as the reduced degree.

`idempotentSplitChart` constructs these coordinates for a finite-dimensional central simple algebra over an algebraically closed extension. It views the image of the idempotent in a splitting matrix algebra as a projection on the column space. Bases of its image and kernel form the adapted basis. The proof extends the corner inclusion and projection maps to the splitting field and uses multiplication by the two projection matrices to identify their images. The diagonal identifications preserve multiplication and the corner identity elements. Comparing the scalar-extended corner dimensions gives the two reduced degrees as the block sizes.

These are the scalar-extended block coordinates for the upper triangular parabolic in Godement and Jacquet, *Zeta Functions of Simple Algebras* (1972), printed pp. 36–39.
