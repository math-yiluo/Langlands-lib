# Geometric Frobenius on the cohomology of a place model

Section 5 of Kottwitz's *On the λ-adic representations associated to some
simple Shimura varieties* (Invent. Math. 108, 1992, p. 661) uses the
special-fibre Frobenius in the Lefschetz trace. This module compares the
operators on small étale cohomology with coefficients pulled back from a
place model.

For each power `j`, `placeGeometricSpecialFrobeniusCoefficientIso` compares
the inverse image of the coefficients under the base-changed closed-fibre
Frobenius with the original coefficients. It first uses the factorization
in `placeGeometricSpecialMap_comp_absoluteFrobenius`. On the absolute
Frobenius factor it uses the canonical identification from the small
étale site. On the residue-action factor it uses the fact that the
projection to the model is preserved.

`modelCohomologyPullback_geometricFrobenius` applies composition for
geometric pullback with coefficients. Since the absolute Frobenius
factor acts as the identity with this coefficient isomorphism, the
result is the operator induced by the local geometric Frobenius residue
action. This equality holds in every nonnegative cohomological degree.
