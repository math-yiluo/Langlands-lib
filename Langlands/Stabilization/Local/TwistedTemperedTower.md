# All tempered presentations in the ordinary Levi maps

In Mœglin–Waldspurger, vol. 2, VIII.1.5 (1), p. 946, the first term of
the compact theta recursion is the ordinary weighted character map
\(\phi_{\tilde M}^{\tilde G}\). The trace on each compact height
component also appears in VIII.1.7 (1), p. 951. `TwistedTemperedTowerStatement`
relates these two uses of the tempered representations when several
ambient groups contain the same Levi.

Over a nonarchimedean local field of characteristic zero, take the
finite ordered system of source spaces in
[TwistedSpectralMaps](TwistedSpectralMaps.md). A `TemperedTower`
specifies a rational inclusion for every strict pair, compatible
height projections and one full lattice frame per group. It assumes
admissible character data, [spectral inputs](WeightedPadic/RationalPhi.md)
for every strict pair and central equivariance for continuous dual
projections with the ambient height based at the Levi origin.
The lower group indices in each model are all
[tempered presentations](WeightedPadic/TemperedOmega.md) on smooth
spaces in `Type 0`. The class spaces and inducing indices of the
models are also small. The spectral models themselves are inputs.

Assume the tempered trace criterion, the
[single inclusion comparison](WeightedPadic/SpectrumComparison.md)
and [spectral support laws](Weighted/SpectralSupportStatement.md).
The conclusion provides a `CharacterTower` with one small index set
per lower group. `Covers` gives a surjection onto it from the tempered
presentations, preserving the compact trace and all the upper weighted
coefficients at once. The trace range is exactly the set of linear
forms on compact orbital classes represented by such traces.
Taking the image of a presentation in all upper class spaces together
with its compact trace permits a common index even when there is no
strictly larger group.

For every strict pair there is a unique almost compact map with the
rational trace identities. On compact inputs the coefficient equations
of the tower characterize its restriction `rationalPhiCompact`. Thus
any ordinary family represented by this tower has the prescribed
ordinary maps at all proper inclusions. The statement concerns the
ordinary term. Conjugation for the family and elliptic transfer
expansions are separate inputs to later comparisons.
