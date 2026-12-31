# Reduction of restriction along induction to preservation of tempered pairs

`TraceImage.InductionRestrictionReduction` is an internal implication. Its
premise is the representation-theoretic input to `realizesWithModel` in
`TwistedStagesProof`, quantified over all the compatible compact pictures of
normalized induction in a full lattice of universe zero. The ambient character
is admissible. The inducing pair may be reducible. At every parameter the
ordinary action on sections must have finite length and tempered constituents,
and must admit an invariant positive form preserved by the origin operator.
The base field is a characteristic zero nonarchimedean local field.

The conclusion is `TraceImage.InductionRestrictionStatement` at the same
representation universe. Thus for admissible characters and a smaller Levi
in Lie dimension, each linear map specified by `IsInduction` sends the proper
layer into the filtration below the Levi dimension, takes some invisible level
into each prescribed invisible level, and pulls polynomial forms back to
polynomial forms.

The implication isolates the use of preservation of temperedness in restriction.
The inner stage of a tower needs a tempered pair with its actual section model
to apply `TwistedStagesStatement`. For the level assertion the ambient induced
pair must qualify as a generator of `blind`. These two uses explain the shared
premise. The implication itself does not assert that premise.
