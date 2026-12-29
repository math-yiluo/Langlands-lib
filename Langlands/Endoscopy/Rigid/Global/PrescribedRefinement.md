# A refinement with specified torus coordinates

For the construction in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §4.2, the local
refinement has specified coordinates in a torus of the dual of
\(\bar H\). `PinnedQuotient` chooses a maximal torus of \(\bar H\)
through which the pinned maximal torus of \(H\) maps. Such a choice
exists by torus factorization.

`coordinates` evaluates a refined central element on cocharacters of this
quotient torus. This is injective since the projection to the plus lattice
is surjective. `pull_coordinates` computes the restriction to the pinned
torus of \(H\) as the character of the ordinary central image, using any
pinned projection. This follows from compatibility of the projection with
the quotient map and the comparison formula for pinned projections.

`existsUnique_refinement` assumes characteristic zero, the local dual
group and endoscopic group data, compatibility of the tori and center,
the reductive model and density hypotheses, and triviality of the
ordinary cocycle. It takes a character \(t\) of the quotient torus lattice
whose restriction maps to the endoscopic element under the pinned
embedding. The conclusion gives a unique `IsRefinedEndoscopicDatum`
element having coordinates \(t\), with the other data fixed.

The proof uses `refinementExists` to obtain a first refinement. Validity
of the pair implies that its quotient map is a central isogeny. Injectivity
of the endoscopic torus embedding identifies the restriction of \(t\)
with the restriction of the first refinement. Its ordinary image is
Galois fixed, so `PlusDescent.existsUnique_plus` supplies the required
coordinates while preserving this image. The pinned image condition
therefore still holds. Injectivity of `coordinates` proves uniqueness.
