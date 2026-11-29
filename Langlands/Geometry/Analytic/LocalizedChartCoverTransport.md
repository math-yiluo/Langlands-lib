# Finite common charts along localized analytic isomorphisms

Let \(A\) and \(B\) be saturated affinoid atlas presentations over
a complete ultrametric field, with an analytic isomorphism between
their localized spaces. Each chosen chart of \(A\) has a finite
cover by contained charts of \(A\) that map isomorphically to
charts of \(B\). The chart-domain isomorphisms commute with their
inclusions into the ambient analytic spaces.

`localizedChartCover` uses a right fraction for the isomorphism
whose two legs are full quasi-isomorphisms. The inverse image of
the chosen chart is a compact analytic domain in the common
source. Take a finite cover of this inverse image by charts
contained in it and use the two quasi-isomorphisms to map each chart
onto a chart in each target. Composing those two chart comparisons
gives the isomorphisms over the two ambient maps.
`LocalizedChartCover.finiteCover` realizes the source cover in the
parent chart algebra using the original bounded restriction maps.

The construction is derived from V. G. Berkovich, *Étale cohomology
for non-Archimedean analytic spaces* (1993), §1.1, Lemma 1.1.2(ii),
printed p. 14 (PDF p. 11), and §1.2, Proposition 1.2.6,
Definition 1.2.9 and Proposition 1.2.10, printed pp. 17–19
(PDF pp. 14–16). It uses compactness and the finite refinement
property of the atlas nets, together with the Library's description
of analytic isomorphisms by two full quasi-isomorphisms.
