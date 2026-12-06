# Compact Levi coordinates of the Harris real line stabilizer

The parabolic projection supplies the nonzero line scalar \(a\), the nonzero real similitude multiplier \(\nu\), the middle Witt block, and the nondistinguished blocks. The homomorphism `harrisRealCompactLevi` takes the phase \(a/|a|\), the sign \(\nu/|\nu|\), and the matrix blocks divided by \(\sqrt{|\nu|}\). Its target is a compact group by compactness of the unit spheres and the complex unitary matrix groups.

The Hermitian form identities of `HarrisWittLeviCompact` show that each matrix block scales the standard form by \(\nu\). A middle coordinate forces the distinguished size to be at least three. A nondistinguished block supplies a definite place. In both situations `harrisRealGroup_multiplier_positive` gives \(\nu>0\), so dividing by \(\sqrt{|\nu|}\) gives a unitary block. When the multiplier is negative, the middle index type and the set of nondistinguished places are empty.

The positive scale `harrisRealLeviScale` is \(\sqrt{|\nu|}\). The relative twist uses \(\log |a|-\log \sqrt{|\nu|}\). `HarrisRealCompactLeviStatement` evaluates the compact coordinates and the scale on the positive and relative split exponentials using `HarrisRealParabolicProjectionStatement`. The positive exponential has identity projection. At the split exponential the line scalar is \(e^t\) and its phase is one.
