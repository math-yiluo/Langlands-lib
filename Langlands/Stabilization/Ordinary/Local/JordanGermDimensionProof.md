# Passing the Jordan count to the test quotient

The rational points of a component over a nonarchimedean local field form a locally compact second countable space by `rationalPoint_locallyCompactSpace` and `rationalPoint_secondCountableTopology`. Thus this space is sigma compact and so is each closed central image.

Apply `traceJordanCover` separately in each component and choose the resulting finite sets of products. The finite trace set is compact. With the central images sigma compact, `traceGermDimension` bounds the dimension of the test quotient by the sum of the sizes of these sets. Sum the componentwise inequalities to obtain the asserted bound.

For `TransferLevels.tests` the central homomorphism is induced by the local central torus embedding. `RationalTest.center_closed` supplies closedness of its image, using the closed embedding on rational points.
