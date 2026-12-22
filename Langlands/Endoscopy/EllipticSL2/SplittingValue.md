# The splitting value and the sign on the root cover

This is a coordinate specialization of Langlands and Shelstad, *On the
definition of transfer factors*, §§3.2 and 3.4. It uses the ordinary
quasi-split factors on the multiplication embedding in SL₂. The base field
for the factor comparison is a nonarchimedean local field of characteristic
zero. The Weil projection is continuous with dense range in the Galois group
of the chosen separable closure.

`IsSplittingPresentation` records a rational splitting on the derived cover,
valid a-data, their transport to the preimage torus and witnesses for the
upper pinning and inversion-set coordinates of `PinningCoordinates`.
The parameter \(s\) scales the positive datum \(2\sqrt d\), and \(t\)
scales the upper root vector. The definition uses only algebraic data.
`IsSplittingPresentation.exists_class` supplies the splitting class whose
image in the norm-one torus is the boundary of \(4dst\).

`splittingValue` is the two-class sign of the splitting boundary relative
to the identity. The norm boundary calculation gives
\(\kappa(-1)\kappa(st)\). Pairing with the nontrivial quadratic fixed
point gives this sign by `quadraticKappa_pairing_div` with denominator one.
`isDeltaIValue_splittingValue` uses the projection formula for the dual
torus embedding to show that this is a value of \(\Delta_I\).

For a regular lift \(p\) represented by \(x\), take \(s\) equal to the
coefficient of \(\sqrt d\) in \(x\). `deltaI_mul_deltaIIIOne_root` uses
`isDeltaIIIOneValue_iff_classSign` and the representative formula to identify
the product of the constructed value with every relative value as
`pinnedRoot t p δ`. Under the character hypotheses of `pinnedRoot_comparison`,
`deltaI_mul_deltaIIIOne_classical` supplies both values and recovers the
coordinate factor `pinnedClassical` for every auxiliary scale by multiplying
the product by the lift sign. This uses the existence of a relative
cohomological value. It makes no assumption on transfer of test functions.
Neither existence of a splitting presentation nor independence of general
Langlands–Shelstad choices is asserted here.
