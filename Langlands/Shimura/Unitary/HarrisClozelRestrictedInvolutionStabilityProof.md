# Involution stability for the Harris transfer with matching at every place

`harrisClozelRestrictedInvolutionStability` proves
`HarrisClozelRestrictedInvolutionStabilityStatement`. Its proof concerns the
actual finite and infinite matching of the two-place supercuspidal Harris
transfer, with conjugate self-dual source, as in Clozel's Corollary 3.4 applied
to the transfer in Theorem 3.3(i). [Clozel, 1991, §3.1, p. 108](https://www.numdam.org/item/PMIHES_1991__73__97_0/)

The involution induces a pullback isometry on the canonical quotient Hilbert
space. Its image of the given summand is closed irreducible. At every finite
place the corresponding two summands share a constituent by the split or
division local comparison. At infinity the conjugate self-dual source gives
an isometric implementation of the twist on the supplied determinant-band
completion. Irreducibility of the full adelic action on that completion
(`cuspidalBandIrreducibility`) allows the original infinite constituent to be identified isometrically with
its twisted image. The division matrix chart and the inclusion of the
infinite group give a common infinite constituent of the two summands.

`divisionAllPlacesUniqueness` compares the original summand with the image
using those constituents. Composing this isometric intertwiner with the
canonical pullback isometry gives `IsInvolutionStable`.
