# Relevant double cosets and the individual Whittaker bound

`WhittakerCosetsStatement` is a geometric criterion for the multiplicity
bound in the regular character calculation of AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3.
It derives distribution symmetry by compact translations and then uses
the same compact types to pass to the contragredient.

Work on a Hausdorff locally compact totally disconnected nonarchimedean
group with regular two-sided Haar measure. Let \(U\) be closed and let
\(\chi:U\to\mathbb C^\times\) be continuous. Assume a sequence of compact
types approximating this pair. The predicate `RelevantCosets` asks for a
measure preserving involutive anti-automorphism \(\tau\) carrying \(U\) to
itself and preserving \(\chi\), with the following property for every
\(x\in G\).

If \(axb=x\) with \(a,b\in U\) always implies \(\chi(a)\chi(b)=1\),
then there exist \(a,b\in U\) such that
\[
 a\tau(x)b=x,\qquad \chi(a)\chi(b)=1.
\]

Under these hypotheses `WhittakerSymmetry` holds. If the compact types
also satisfy `CompactType.Stable`, every nonzero \((U,\chi)\)-functional
on an admissible irreducible complex representation spans its functional
space, with unique scalar coordinates. The double coset condition is a
geometric input for the particular group and datum.
