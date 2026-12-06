# Restriction to the distinguished multiplicity packet

Kottwitz uses both the central character and the infinitesimal character of
the contragredient coefficient to specify the real packet. The signature
product and packet conditions occur in Section 1 of *On the λ-adic
representations associated to some simple Shimura varieties* (1992), printed
pp. 655 and 657. A distinguished-factor comparison must therefore transfer
these two conditions as well as square-integrability.

`HarrisMatrixMultiplicityPacketStatement` sends a member of the full signature
matrix packet to a member of the distinguished matrix packet for every
continuous irreducible unitary type of the compact complement with nonzero
multiplicity. The index type is finite and the three measures are Haar.
The distinguished central character is the pullback along
`harrisMatrixDistinguishedCenterInclusion`. The prescribed Lie action is
restricted along `harrisFactorLieInclusion`.

The square-integrability comparison gives the distinguished discrete-series
condition. The signature product shows that the image of the distinguished
center commutes with the full group. The resulting central scalar acts on
every coordinate of a multiplicity tuple, which gives the restricted central
character.

At the Lie algebra level, the complement to the distinguished summand
commutes with that summand because their matrix supports are disjoint.
`centerMapOfComplement` therefore maps the distinguished enveloping center
into the full enveloping center. Its elements act by the prescribed scalars
on the full compact-finite space. The coordinate maps intertwine the Lie
actions and hence their extensions to the enveloping algebra. Since the maps
jointly determine each compact-finite multiplicity vector, the same scalars
act on the distinguished multiplicity space.
