# Projected heights for translations of the minimal Levi

The height algebra in `FacetIwahoriHecke` records orthogonal projection to the flat for the chosen Levi. This module compares that projection with the unnormalized character used in Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées* (2009), §§4.3–4.4.

A rational direction gives a real vector in the invariant flat by the formula for scalar extension on integral characters. The minimal roots vanish on every invariant direction. Applying this to the pairing defining the chosen parabolic shows the minimal roots lie in its Levi. The centralizer criterion for restricted charts then factors the minimal Levi inclusion through that Levi.

Suppose the heights of a minimal Levi point agree with the direction $l$ on all its rational characters. Evaluate the height vector of its image on each rational character of the larger Levi. The factorization, compatibility of character restriction and the chart projection identity give the same evaluations as `flatHeight` of $l$. Injectivity of the evaluation map proves `heightVector_minimal`.

For the monomial function of this height, right invariance and value one on the base compact follow from the compact invariance and normalization of the parabolic height. The left transformation law on any subgroup of the parabolic follows from additivity there.
