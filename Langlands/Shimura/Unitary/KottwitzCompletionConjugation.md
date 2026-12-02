# Conjugation of the local factors of a CM algebra

The CM conjugation induces a valuation-preserving ring equivalence from the
completion at the conjugate place to the completion at the original place.
`completedConj_completionMap` uses density to compare the two completion maps
from a base field fixed by conjugation.

`tensorConj` takes the tensor of the semilinear coefficient conjugation and
the given second-kind involution. This equivalence reverses multiplication
and, by a pure-tensor computation, gives the component of the rational
involution on the published place tensor decomposition. If the involutions of
the original basis vectors have integral coordinates at both places,
`tensorConj_integral_iff` identifies the two completed lattices. The two
implications use the expansions in the completed bases and the formulas for
the equivalence and its inverse on pure tensors.

The indexed maps transport the corresponding conjugate factor to a
specified place. The two conjugations in a cycle restore the coefficient
and tensor values, by density for coefficients and by surjectivity of
the place tensor decomposition for tensors.

These comparisons supply the conjugation and integrality conditions in the
standard chart used for condition (a) of Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 655–656.
