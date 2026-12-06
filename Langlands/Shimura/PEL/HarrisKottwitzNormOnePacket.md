# The norm-one packet for the Harris signatures

Assume \(3\le n\) or that there is a real place other than
`C.distinguished`. The multiplier is positive in this range, so the
Library's slice \(\nu^2=1\) is the multiplier-one group \(\nu=1\).
The latter is the product of the signature unitary groups. See Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*
(1992), printed pp. 654–655 (PDF pp. 2–3). The packet condition on the
similitude group comes from the two character conditions on printed p. 657
(PDF p. 5).

Given a measure \(\mu\) on the slice and a central character \(\chi\) of
the coefficient representation, `IsNormOnePacketMember` tests unitarity
and square-integrability for pairs of matrix stabilizer-finite vectors.
On the intersection of the slice with the full real centre, the action
has character \(\chi^{-1}\). The action of the centre of the norm-one
enveloping algebra has the same scalars as the restriction of the
contragredient coefficient Lie action to the norm-one Lie algebra.

`HarrisNormOnePacketComparisonStatement` gives an equivalence between
the full and norm-one packet classes for an irreducible coefficient with
central character \(\chi\). Both quotients use bounded invertible
intertwiners of the Hilbert actions. The comparison holds for every
measure \(\mu\) on the norm-one group.

The proof uses restriction and scalar extension on the original Hilbert
spaces. At the prescribed central character the two finite-vector spaces
coincide as submodules, and both square-integrability tests use the same
matrix coefficients. The canonical linear equivalence of the finite-vector
spaces conjugates the restricted Lie actions. Conjugation of their
enveloping-algebra actions preserves the scalar action of each central
element by `commonCharacter_conj_iff`. The central character on the positive scalars fixes the
split-centre part of the full infinitesimal character.

Continuity of the inverse coefficient character follows from
irreducibility and finite dimensionality of the coefficient module,
with finite dimensionality itself deduced from irreducibility. Its
restriction to the real exponential is a continuous homomorphism from
the additive real group to the complex units, hence a complex exponential
with a derivative at zero. Extension by this character gives a preimage
of each norm-one class. At the fixed full central character a norm-one
intertwiner also intertwines the full actions, giving injectivity.
