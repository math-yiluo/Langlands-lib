# Choosing the ordinary groups and their local standard images

`LateOrdinaryStatement` uses Arthur's parametrization of simple twisted
endoscopic data for general linear groups in §1.2, pp. 11–12. It applies the
rule to the primary pairs and their Arthur factors from Proposition 7.2.1,
pp. 398–399, and to the supplementary sum of §5.3, p. 271, and §7.2, p. 401.

An ordinary datum is recorded by the dimensions $(N_O,N_S)$ of the
orthogonal and symplectic parts of the dual standard representation and a
Hecke character $\eta$. This uses the character convention of global class
field theory. `Datum.Realizes` requires positive total degree, one part
zero, the prescribed sign, even $N_S$, and $\eta^2=1$. When $N_O=0$ the
character is trivial. When $N_O=2$ it must be nontrivial for ellipticity.
The orthogonal sign is $+1$. In even positive orthogonal degree the
character gives the discriminant of the quasi-split even orthogonal group.
The full even orthogonal indexing convention is retained at the local keys.
In odd orthogonal degree the group is symplectic and the character records
embedding information. In symplectic dual type the group is split odd
special orthogonal. The triple describes the group and embedding up to
Arthur's indexing convention. This formulation does not construct group
schemes or an L-homomorphism.

Assume an ordinary assembly, its supplementary component conclusions for
all marks, and finite data with the tests and discriminant identities of
`LateFinite` and `LateDeterminant`. `PrimaryForms` specifies invariant
pairings on each primary local parameter at the distinguished place and
every auxiliary place. Their signs multiplied by the Arthur signs give
the ambient sign. A primary with alternating form has trivial central
character, and an orthogonal primary of degree two has nontrivial central
character. These last two global constraints are hypotheses on the lifts.

`Classified` characterizes the unique triple for a given degree, sign and
character. `OrdinaryGroups` asserts this characterization for the primary
pairs, the individual Arthur blocks, the original sum, and each enlargement
by one more copy of a block. The enlarged triple adds the two dimensions
separately and multiplies the characters. This is the block inclusion
condition at the level of the indices. The selected sign is fixed throughout.
A doubled representation can also admit a form of the opposite sign.

`Datum.At` checks the original dual dimensions and the pullback of the
character at the distinguished and auxiliary places. `Datum.AddedAt` gives
the sign on the marked block and on its direct sum with a fitted
representative of the original key. The enlarged character restricts to
the Weil determinant of this direct sum, including in odd orthogonal degree.
The statement supplies a mark of least full block degree and an auxiliary
place detecting its doubled component as in `LateSupplement`. The local
determinant and sign formulas hold at that same place because they hold for
every mark and place. No arithmetic existence of the initial data or local
packet comparison is asserted here.
