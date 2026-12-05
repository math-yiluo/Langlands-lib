# The identity permutation

The standard integral in `Basic` for the identity permutation uses the trivial
Weyl representative and the original unipotent radical as its target radical.
There are no inversion coordinates. The product measure over the empty
coordinate set has mass one, and its pushforward to the quotient has the same
mass. Source-unipotent invariance makes the integrand constant with value the
original induced function at the point of evaluation. Scalar integration of
this constant and uniqueness of the weak integral give the identity map.
The tensor reindexing at the identity permutation is the identity equivalence.

`exists_identity_presentation` takes the unnormalized presentation given by
`UnnormalizedPresentationExistence`. The convergence condition is vacuous
because the inversion set is empty, so this presentation is regular everywhere.
The empty normalizing products from `NormalizingFactor` both equal one. The
unnormalized presentation is consequently also a normalized presentation, and
its values are bijective. This is the identity case of the normalized operators
of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1, p. 607.
