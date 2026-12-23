# Canonical resolutions for simple groups

`HeckeSystem.SimpleFamily.Frames` chooses one `HeckeDiscrete.SpectralFrame`
for each simple datum. Each frame requires common norms, an adapted frame
whose signed squares satisfy `AdelicTwist.HasCartanCasimir` and localization
of the corresponding discrete eigenvectors. When the canonical quotient
is compact, `HeckeDiscrete.SpectralFrame.ofCompact` supplies localization
by `canonicalHalfMass_of_compact`.

`Frames.resolutions` uses the counted spectrum of each frame, with
the smooth model at the initial set of places for that group. These
resolutions supply `Resolutions.traceable` and `Resolutions.finiteMultiplicity`
from `HeckeFamilyCount`. `Frames.spectralBounds` specializes
`SpectralFrame.spectralBound` to the transfer map for each datum,
at any fixed radius and Hecke label. The bound may depend on the
datum and on the test function bound.

`Frames.bounded` consequently gives finite character support uniformly
on each such test bound. `Frames.characterInputs` uses this construction
through `Resolutions.characterInputs` at each label outside the parameter
image. Isolation of every associated model expansion remains a hypothesis.
