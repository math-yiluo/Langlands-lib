# Haar measures and compact support in the extension

The extension is the disjoint union of two open copies of the original group.
`map_comap_eq_restrict_of_translate` identifies the restriction of Haar measure to a
translated component with the pushforward of its pullback from the first component.
Consequently the integral of a test function extended by zero from the odd component
is its integral on the original group. On the extended torus the same argument gives
mass twice that of the original torus.

At a regular odd parameter the conjugation integral over the extension is twice the
original twisted-conjugation integral. For the even component this follows from the
conjugation identity, and for the odd component one uses left translation by the swap,
which commutes with the odd torus point. To justify this decomposition for Bochner
integrals, the proof uses `twistedOrbitProper` at the singleton compact set consisting
of the unitary parameter. The pullback of a compact support along its orbit map is
compact, and its two continuous images cover the support of the extended orbital
integrand.

The measure and support calculations transport the compact twisted orbital integral
of Clozel and Labesse, Théorème A.1.1, printed p. 121, through the matrix extension.
