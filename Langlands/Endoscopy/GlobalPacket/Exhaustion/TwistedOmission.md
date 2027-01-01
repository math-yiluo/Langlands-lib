# A shorter family identity at a nonsingleton parameter

This is a sufficient condition for `RemainingForms` in the comparison for
Arthur, *The Endoscopic Classification of Representations*, Theorem 1.5.2,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, Theorem 2.5.2. It specializes the Library's twisted
comparison of regular and elliptic weights to the Hecke expansion of
`AtParameters`.

Fix a parameter $φ$ with block count different from one and a subset of the
simple sites. `RetainedExpansion` relates the following inputs on the same
connected reductive centralizer with nonempty twisted fibre.

* On sufficiently large levels for each test, use displays consisting of
  nonzero spectral pairs. Require `DiscreteBlocks` and the regrouping
  `RegularAt` on the actual joint fibre, with one lift and factor two.
* For every compatible family matching the test, require `EllipticAt` with
  the same sign and factors. In this regrouping use zero at each omitted
  coordinate, and the actual stable value at every retained coordinate,
  including all product sites.
* The twisted values agree on regular Weyl elements and elliptic
  representatives with a common function of the test.

`TwistedOmissionStatement` concludes the identity for the retained sum.
The zero in the elliptic array defines the array to be regrouped. No
vanishing of the actual stable forms at the omitted sites is assumed.
Constructing both regroupings and the common values is a separate
representation-theoretic hypothesis. The implication does not address
the single-block case.
