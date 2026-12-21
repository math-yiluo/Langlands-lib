# A trivialization of the twisted regular orbit

`twistedSpringerOrbit` proves `TwistedSpringerOrbitStatement`, the
functorial form of Ngô’s Lemma 3.3.1 in *Le lemme fondamental pour les
algèbres de Lie*, §3.3, p. 42. The trivialization uses the descended
Kostant section. For a twisted Kostant pair `K` in good characteristic,
`SectionSymmetry.ofKostant K hg` gives the symmetry and `twistedRegularOrbit`
gives the smooth surjection onto the regular open. These are the inputs to
`regularSpringerOrbit` for any integral parameter on the disc. The proof
uses no generic regular semisimplicity assumption.

## The orbit map

For a general section with symmetry `q`, pull the group and the section
stabilizer back to the disc. The orbit of the reference section lies in
the regular open by `referenceRegular`. Conversely, `localFrames` gives
fppf local frames in which a regular section takes the reference value.
The stabilizer identification `q.stabilizer a` and the frame torsor
construction `FppfTorsor.orbitFrameTorsor` then allow reduction to the
stabilizer. The resulting `regularOrbitIso` identifies the local Picard
functor with the regular subfunctor. Its forward map twists the trivial
framed torsor with its reference section, and commutes with change of
test algebra.

## The action on the whole fibre

Write \(e\) for this isomorphism on a test algebra and \(i\) for the
inclusion of regular points. First `regularOrbit_mul` expresses the action
law on the regular part. Applying \(i\) and then `regularInclusion_smul`
gives
\[
  i(e(j\ell)) = j \cdot i(e(\ell))
\]
for the action `q.action a` on the whole Springer fibre. In particular,
\(e(1)\) is a regular point. For two regular points \(e(x)\) and \(e(y)\),
the translation \(y/x\) takes the first to the second. Any translation
\(j\) with this property satisfies \(jx=y\) by injectivity of the subtype
inclusion and of \(e\). Right cancellation yields uniqueness.
