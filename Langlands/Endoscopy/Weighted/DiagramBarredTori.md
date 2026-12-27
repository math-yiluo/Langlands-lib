# The three covers at an unramified diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3,
pp. 147–151, identifies the neutral fixed torus with the torus of
the barred ambient group and uses its ambient simply connected cover
in the comparison on p. 151. `DiagramOriginalDirection.Barred.Covers`
uses the first centralizer and the barred pinning of the original
connected centralizer of an unramified diagram. It records their
derived covers, the barred endoscopic group with its derived cover,
base compatibility on the ambient cover and the inverse endoscopic
torus identification on cocharacters. The action condition asks for
a Weyl correction to the barred endoscopic star action so that its
map through the ambient cover to the actual fixed torus intertwines
it with the ordinary Galois action there.

`tori` takes the period and quotient from `diagramUnramifiedCoordinates`.
The inclusion is the fixed map in reference coordinates after the
cocharacter equivalence from the barred pinning. The equivalence is
bijective, so the fixed map gives injectivity and the required image.

Suppose the endoscopic coordinate on the first centralizer induces
the identity, as for `actualReference`. Then `compatible` uses
`originalAction` as the common lift. The projection square follows
by writing a cocharacter in the original torus coordinates and using
`actualAction` on the first centralizer. The fixed square uses
`comparedAction` for the comparison of the two pinnings of the
original centralizer. Cancelling that same comparison in the
endoscopic action condition proves the third square.

For `DiagramCoverTori.Rows` on these tori, `lie` uses the three
squares to construct the Lie datum. `parabolic` also takes the
ambient chamber, original Borel and compatible datum equivalence,
base preservation by the twist and the two reference regularity
tests. It applies `Barred.parabolicCover` with the identity comparison
on the ambient cover. The table uses the supplied indivisible
representatives and their minimal periods by construction.
