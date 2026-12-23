# Ramified cancellation on the covering Levi

This is a consequence of the compact character and common measure
comparisons for the ramified case of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 155. It permits a covering Levi with
central torus.

`CoveringLevi.PinnedAlignment.AdjointSquare` places the standard Levi and
adjoint map in a square with the actual covering Levi inclusion and the
common integral adjoint quotient. The square, the pinned alignment and the
integral family are inputs. `isogeny` follows on the generic fibre of the
quotient of the semisimple cover. `lifted` uses the flat local lift through
the standard Levi, and `compatibility` differentiates the square.

For a compact torus element, `action` uses its integral section. The torus
lift ensures that conjugation fixes the split torus defining the weight,
giving a `WeightedMotion`. A match in the orbit of the rational image
supplies a rational Levi element. Pull it back along the pinned isomorphism
and use its inverse to correct the motion. The desired equality on the
cover follows by injectivity of the differential of the central isogeny,
using `compatibility` and equivariance of the differential.

`transforms` combines the permutation for one shifted match with the
change of variables for the weighted integral. This requires compact
volume one for the original stabilizers on that twist and the integral
coordinates of the pinned adjoint torus. The resulting `Transformation`
acts on Lie factors and on all refined group coefficients by the same
character, and preserves the weighted total over faces.

Given the first root condition and nontrivial action of absolute inertia
on the barred pinning, `ramified` chooses a point where the compact
character is nontrivial. The permutation has no fixed points by
nonvanishing of the Lie factors. Reindexing the sum of the products of
Lie factors and weighted totals multiplies it by that character value,
so `weighted_zero` follows. The formula for one twist gives `twist_zero`.
With the regular comparison the average gives `transferred_zero`.
