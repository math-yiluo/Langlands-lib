# Auxiliary evaluations on a diagonal pencil

`DiagonalModel.Branch` describes a chart of the pencil embedded integrally
in the separable closure of a local field. It records a finite unramified
quotient, a homomorphism to the deck group, equivariance of the chart,
and a residue degree measured over the constant field of the model.
The cardinality equality forces the degree to be positive. No surjectivity
onto the deck group is required.

Given compatible sections, `Branch.rational` derives the Galois action
on their basic invariant values. Commuting the chart with the deck
transformation reduces the calculation to applying a linear map to the
matrix relation on the pair of sections. Thus, with compatible constant
field structures, `Branch.evaluation` gives a `SimpleEvaluation` from
the single additional bound that the reduced discriminant has order at
most one. `Branch.polynomial` relates this test to polynomial evaluation
in the chart ring.

`splitBranch` uses the expansion on the prescribed split side of the
pencil with trivial deck map and degree one. Here `split_order` proves
order zero. The constant term is the reduced discriminant evaluated at
the prescribed split coordinates. It is nonzero by regularity for the
ambient discriminant. Both the resulting power series and its inverse
have integral images, forcing the valuation of the image to vanish.

This is an internal construction for the auxiliary local tests of
Halleck-Dubé, §16.4, Lemmas 16.20–16.22 (pp. 158–165). It deals with a
given chart and sections. It does not construct all auxiliary places or
prove the order bound away from the prescribed split branch.
