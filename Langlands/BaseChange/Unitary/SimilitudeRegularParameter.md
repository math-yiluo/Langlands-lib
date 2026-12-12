# Regular rational parameters at finite places

`isSimilitudeRegularAt_of_rational` transfers regularity of a rational point
from one finite completion to any other. It uses the closed represented
centralizer of the rational section. The representation commutes with base
change and identifies its range on each affine test algebra with the
centralizer of the localized rational point. At the first completion those
ranges agree with those of the given torus, so the two closed subgroups are
isomorphic there. Torus descent to the number field and base change to the
second completion give the required local torus.

`commute_of_regularCentralizer` lifts elements of the centralizer to points of
its representing torus. Commutativity of that torus supplies commutativity on
every affine test algebra, including the coefficient algebra of a Weil
restriction.

This supplies the local use of regular rational parameters in the regular
elliptic sums of Clozel, *The fundamental lemma for stable base change*,
Duke Math. J. **61** (1990), p. 291, (6.20) and (6.22).
