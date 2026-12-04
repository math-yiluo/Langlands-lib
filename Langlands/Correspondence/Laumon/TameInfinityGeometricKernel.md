# Comparison of the Fourier kernels on the punctured chart

Let `Z` be the geometric generic fibre of the punctured tame chart `t ≠ 0`.
`nonempty_tameInfinityPuncturedGeometricKernelIso` states that the inverse image to `Z` of
`infiniteFourierChartKernel` for the input `tameInfinitySourceInput` is isomorphic to the shift
by one of the inverse image of the tame kernel `tameInfinityKernel`. The first inverse image is
taken along the composite with the inclusion of the punctured chart into the compactified Fourier
chart, the second along the inclusion into the tame chart. The kernel at infinity carries the
Fourier shift by one, which the tame kernel does not.

Both kernels are extensions by zero from opens: the affine Fourier plane for the kernel at
infinity and the open `tt' ≠ 0` for the tame kernel. `Z` maps into both opens
(`TameInfinityGeometricCoordinates`). Composition of inverse images and the units of extension by
zero for the open immersions, which are isomorphisms, identify the inverse images of the extended
kernels with the inverse images of their integrands. On the affine plane,
`finiteFourierKernelRestrictionIso` identifies the integrand with the tensor product of the
pulled-back input and the Artin–Schreier kernel.

The Kummer factors agree because the first coordinate of `Z` in the affine plane factors through
the punctured source line. There the input restricts to the inverse image of the Kummer line
under inversion (`tameInfinitySourceInputRestrictionIso`), and composing with inversion recovers
the Kummer map of the tame kernel. The Artin–Schreier kernel on the plane is the Artin–Schreier
sheaf of the pairing `xx'` (`nonempty_arithmeticFourierKernel_iso`). The Artin–Schreier factors
then agree by functoriality of Artin–Schreier sheaves under inverse image
(`nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback`) and the coordinate identity
`xx' = 1/(tt')` (`tameInfinityPuncturedGeometric_pairing`). A private lemma states this step for
arbitrary schemes over the base field and two functions with equal pullbacks. Monoidality of
derived inverse image gives the isomorphism of tensor products. Inverse image commutes with the
shift; a private lemma for composites of functors applies this to the shifted kernel.

The coordinate and kernel comparisons implement Laumon's calculation in (2.5.3.1)–(2.5.3.2),
printed pp. 165–167, of Laumon 1987.
