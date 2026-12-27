# Lifting the barred endoscopic comparison through the derived covers

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3,
pp. 150–151, the inverse barred torus identification maps cocharacters
of the endoscopic torus to those of the ambient simply connected cover.
`DiagramDerivedCover.corootEquiv` realizes the latter lattice as the
integral coroot lattice of the ambient group. It uses the injectivity
and image of the covering map. The inverse followed by the covering
map is the inclusion of the coroot lattice.

At an unramified diagram let `R` be the barred pinning of the original
connected centralizer. `R.inclusion` is the cocharacter map into the
original group through the actual neutral fixed torus. `R.Comparison`
takes a quasi-split pinned endoscopic group, an identification of its
cocharacter lattice with the coroot lattice of `R.group` and a Weyl
correction making the map into the fixed torus Galois compatible.
The remaining data compare the roots of the first centralizer and the
barred endoscopic group, with compatible simple roots, barred ambient
root indices, indivisible representatives and the root and coroot
identities of `DiagramCoverRows`. Here all these conditions are on the
groups below the covers.

`Comparison.covers` chooses based covers by
`DiagramDerivedCover.nonempty_based`. The first centralizer is
connected reductive by the integral diagram, the original connected
centralizer by its quasi-split model, and the barred endoscopic group
by the assumed quasi-splitness. Composing the given identification
with the inverse of `corootEquiv` gives the identification into the
ambient covering torus. The inverse formula proves the action
identity after this change of coordinates.

`Comparison.rows` lifts the simplicity condition through the two
based index bijections. The first and barred evaluations and the
first coroot identity persist by construction. The inverse formula
on the ambient covering torus gives the remaining evaluation and
coroot identity. Thus both the geometric covers and the comparison
rows for `DiagramBarredTori` are available from the stated lower
root data.
