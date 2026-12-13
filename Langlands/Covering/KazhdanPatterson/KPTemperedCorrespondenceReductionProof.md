# Reduction of the essentially tempered correspondence

`kpTemperedCorrespondenceReduction` proves
`KPTemperedCorrespondenceReductionStatement`, the implication underlying the
full-group case of Zou (2023), Proposition 3.20. The hypotheses are the
discrete correspondence, the tempered classification on the cover,
compatibility of lifts with normalized products, uniqueness of the covering
lift at fixed central character, irreducibility and temperedness of linear
products of square-integrable factors, and the common exponent property
for essentially tempered linear products. All six enter as hypotheses.

First extend the given rank-$r$ Steinberg data to a family, retaining the
chosen local splitting data at rank $r$. A twist by $s$ on the cover
corresponds to a twist by $ns$ on the linear group. This holds both for
the character identity and for the characters evaluated on scalar power
lifts.

## From the linear group to the cover

Write the metic representation as a normalized product. By the common
exponent hypothesis, twisting each factor by $-b$ makes it square integrable.
Set $s=b/n$. The scalar characters remain trivial on the roots of unity,
so the discrete correspondence supplies genuine square-integrable factors.
The normalized linear product has scalar character equal to the product of
the twisted scalar characters. Pull this action back through the twisted
product equivalence. By uniqueness of scalar action, it agrees with the
prescribed linear character twisted by $-b$.

Consequently the covering central character twisted by $-s$ has precisely
the required block scalars. The Hilbert pairing supplies the comparison
with trivial cochain and the skew and radical identities, so a genuine
product with this central character exists. Apply the tempered classification
and the product lift hypothesis, then twist back by $s$. This restores both
the prescribed character and the original linear representation. The cover
lift uniqueness hypothesis gives the isomorphism with any other such lift.

## From the cover to the linear group

Normalize by a single exponent $s$ valid for all Haar measures. Decompose
the tempered twist as a product by the classification hypothesis. The
product has the prescribed covering character twisted by $-s$, by
uniqueness of scalar action. Apply the discrete correspondence in the
other direction to the factors. The linear product hypothesis gives an
irreducible tempered product. Its scalar character is the product of those
of the factors, which agrees with the prescribed linear character twisted
by $-ns$ by the block scalar identity. Apply compatibility of lifts and
twist back. Twisting the linear factors by $ns$ exhibits the resulting
representation as metic and the opposite twists cancel on the cover.
