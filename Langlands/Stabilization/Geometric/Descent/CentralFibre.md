# Rational descent on a central semisimple fibre

James Arthur, *A stable trace formula II. Global descent formulas*, §1,
(1.4), and §2, pp. 25–28, (2.8) and Corollary 2.2(a), motivate the following
calculation of the right side of (2.8) when the semisimple class in the
quotient is central.

For a central section the identity of the group represents its point
centralizer. Indeed every test point commutes with the base change of the
section, and every test point is in the image of the identity.
`CentralSection.fullIso` compares this representation with the chosen
full centralizer by uniqueness of representing objects. The induced
homeomorphism transports connectedness of the ambient reductive group.

At a central rational class, local conjugacy implies equality of local
representatives, since the rational representative stays central at each
place. Injectivity of localization at a nonempty set of places now gives
equality of rational classes. A set containing the archimedean places is
nonempty and detects the global component. Since centrality also descends
from the localization, `RationalFibre.subsingleton_of_central` follows
without a simply connectedness assumption.

For any term of the sum the image in the quotient is therefore central.
`InvariantSum.central_inner` uses connectedness and the connected case of
`SingleRational` to evaluate the inner expression at its Jordan coordinate.
The outer sum has finite support by the subsingleton result. Every nonzero
outer weight is one. Thus `InvariantSum.central_descent_iff` identifies
(2.8) with two conditions. The ambient coefficient must vanish if all
weights vanish, and must equal the indicated coefficient for every
nonzero weight. This calculation leaves both coefficient assertions to
be proved.
