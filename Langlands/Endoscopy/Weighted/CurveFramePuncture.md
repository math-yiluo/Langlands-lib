# From punctured discs to the geometric generic point

Use the family discs over the algebraic closure for a smooth separated
curve over a perfect field. Assume its geometric curve $Y$ is integral
with noetherian underlying space. For a closed place $x$ and a chosen
coordinate, `CurveFrame.branch` is a morphism from the whole punctured
family disc over $x$ to $\operatorname{Spec}\mathcal O_{Y,\eta}$ over $Y$.
The construction works simultaneously for all branches of $x$.

First every point of the disc projects to a generalization of $x$.
Indeed the projection factors through the original power series disc,
whose closed point maps to $x$ by the centre identity and the constant
coefficient map. Given a finite set of marked closed points, an unmarked
disc therefore maps into the complement of the marked fibres. For a
marked point the puncture maps into the complement by the overlap arrow
in the Cartier diagram. This proves `punct_away` in both cases.

Any open containing $\eta$ receives the generic section. Applying
`spread_places` with the open immersion as target shows that this open
contains the complement of a finite set of marked fibres. Every point of
the puncture therefore maps into every neighbourhood of $\eta$. Mutual
specialization gives equality with $\eta$.

For `stalkLift`, pull back the map from the spectrum of the local ring
along the given test. The pullback projection is a flat quasi-compact
monomorphism. It is surjective because the closed point of the local
scheme lies over the common image of the test points. The projection
is thus an isomorphism, and its inverse gives the factorization.

Finally, the geometric generic point lies off all marked fibres. If its
image were a closed point, surjectivity of the projection and specialization
would make the original curve a singleton, contradicting dimension one.
This gives `genericOpen`. The lift of an unmarked disc along the open
immersion is `discOpen`.
