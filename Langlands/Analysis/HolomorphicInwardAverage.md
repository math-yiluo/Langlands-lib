# Cauchy averages along affine complex lines

For an open domain and a fixed complex direction, the parameters whose affine circles stay in the domain form an open set. This follows from compactness of the circle. The Cauchy average along those circles is holomorphic in the center parameter by `SeveralComplex.differentiableOn_circleIntegral_of_continuousOn`.

The comparison uses a disk slit along its nonpositive real radius. This disk is star-convex from a positive real point and is dense in the disk of the same radius. If the transported function agrees with a comparison germ along a positive real interval, the one-variable identity theorem gives equality on the slit disk. Continuity gives equality on the integration circle inside that disk's closure. The Cauchy formula for the germ then gives the value at the center.

This is a local Cauchy-integral argument for the type of holomorphic extension across complementary singularities used in Casselman and Miličić, *Asymptotic Behavior of Matrix Coefficients of Admissible Representations*, Lemma 6.1 and Appendix A.1.8 (1982).
