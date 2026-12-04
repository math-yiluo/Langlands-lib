# Triviality from adic restrictions

Let \(f : X \to \operatorname{Spec} R\) be proper over a noetherian local ring,
with maximal ideal \(\mathfrak m\). For an ideal \(I\), `quotientBaseChange f I`
is the base change of \(X\) to \(R/I\), and `quotientBaseChangeTransition`
compares the base changes for nested ideals.
`nonempty_iso_unit_of_trivial_on_thickenings` shows that a line bundle on \(X\)
is trivial when its pullback to every base change along \(R \to R/\mathfrak m^n\)
with \(n > 0\) is trivial.

The proof applies the degree-zero case of `properAdicCohomologyStableImage`.
For some \(n\), the images in the first quotient of the sections of the
\(\mathfrak m^n\)-quotient and of the global sections agree. For a
quasi-coherent module, `IdealAdic.closedFibreIso` identifies each ideal
quotient with the pushforward of the pullback to the corresponding base change.
Compatibility of the quotient projection with the adjunction unit then turns
the transition map into ordinary pullback of sections along
`quotientBaseChangeTransition`. So the frame of the trivialized bundle on the
\(\mathfrak m^n\)-thickening has the same image on the closed fibre as some
global section \(s\).

The section \(s\) therefore generates the bundle on the closed fibre. Its
non-generation locus is closed, and properness makes the image of that locus
closed in \(\operatorname{Spec} R\). The image misses the closed point, and every
nonempty closed subset of the spectrum of a local ring contains the closed
point. So \(s\) generates everywhere, and it trivializes the bundle.
