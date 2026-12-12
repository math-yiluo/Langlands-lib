# Positive kernels and compact cutoffs on the norm-one group

A smooth nonnegative bump at the ambient algebra's identity can be chosen
with compact support inside the ball of radius `1/2` around the identity.
The ball lies in the units, so the preimage of the support in the norm-one
group is compact. The restricted bump has strictly positive Haar integral
because it is continuous and equals one at the identity. Dividing by that
integral normalizes its mass to one.

`IsMonotoneCompactCutoffSequence` requires increasing continuous cutoffs
with compact support and values in `[0, 1]`. On each compact subset of
the norm-one group, the cutoffs eventually equal one.
`exists_monotone_zeroGroupCutoffs` uses a compact exhaustion in which
each term lies in the interior of the next. Urysohn's lemma gives a cutoff
equal to one on the term and zero off the interior of the next. This
choice makes consecutive cutoffs pointwise ordered. Every compact set
lies in an exhaustion term.
