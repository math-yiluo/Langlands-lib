# Rational descent at a central semisimple part

`MeasuredSystem.central_descent` proves the central part of James
Arthur, *A stable trace formula II. Global descent formulas*, Corollary
2.2(a), (2.8), under the conditions in `CentralData`. This calculation
uses the elliptic recursion of *A stable trace formula I. General
expansions*, §7, (7.3)–(7.4).

For quasi-split \(G\) the hypothesis is that the groups in the contributing
descendant presentations are also quasi-split. `quasi_descent` applies
(7.4) to the ambient coefficient and every unipotent coefficient in
each normalized rational orbit. This identifies both sides with ordinary
descent, including finiteness of the weighted outer support.

For non-quasi-split \(G\), `CentralData` requires preservation of bounded
global parts by the auxiliary images and realization of their central
classes by bounded central lifts. At each nonzero weight it requires a
central presentation with the matching and germ properties in
`CentralJordanTransport`, and invariance of the original elliptic forms
under the indicated translations.

`CentralFibre` reduces the calculation to two assertions. With all
weights zero, `MeasuredSystem.central_zero` excludes a nonzero coefficient
by bounded global support. With a nonzero weight, the fibre has one
member, the weight is one and connectedness removes the component
normalization. `CentralPresentation.nonquasi` identifies the remaining
coefficient with the ambient coefficient by translation and proper
transfer. These arguments do not require Global Theorem 1 at the ambient
group. The construction of `CentralData` is left open.
