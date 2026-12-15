# Recognizing the prescribed family in the full discrete expansion

Choose pairs by `kpTamePairExpansion` before fixing the character, family
or test. The scalar identities for the reference summand include the
Hermitian condition. Extend the given orthogonal family $A$ by
`exists_orthogonal_irreducible_family_superset` to a decomposition $B$ of
the discrete part. Apply the expansion to $B$ and use
`TameDiscreteExpansion.wordSum` to include zero terms.

Each nonzero diagonal weight belongs to the joint support. Its summand $X$
is therefore in $B$, genuine and discrete with the required fixed vectors.
The range condition and `kpDiscreteTraceWeight_central` give the central
action. At each outside place `kpTameCommonPair` identifies equality of
trace and determinant with sharing a model with the reference. Thus every
member of $A$ on the support matches. Conversely a matching term is in the
packet, hence contained in the closed span of $A$. If $X$ were outside
$A$, every member of $A$ would be orthogonal to $X$ and so would their
closed span. This would force $X=0$, contradicting irreducibility.
