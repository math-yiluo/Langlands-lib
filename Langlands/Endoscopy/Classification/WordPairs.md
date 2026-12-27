# Repeated self-dual blocks and proper presentations

`RepeatedSelfDual` asks whether the full block multiset contains a block $b$ fixed by conjugate duality with multiplicity at least two. Both parities count. This is a criterion for the existence of a positive presentation by self-dual blocks in the p-adic degree argument. It uses the block decomposition and parabolic conventions of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, pp. 19–20 and 29–33.

## The criterion

`PairRemoval.repeated_iff` assumes [pair removal](PairRemoval.md), `Presents`, non-temperedness and injectivity of conjugate duality on block names. Under these hypotheses a repeated self-dual block exists exactly when some `Presentation` has positive length.

* Every self-dual factor of a proper induction occurs in each of the two added multisets. In particular a positive presentation gives such a block by taking its first factor.
* Conversely, a fixed block in the full multiset is either good or in the chosen bad half. Indeed, if it appears on the dual side of the bad half, injectivity identifies its preimage with itself. Remove two copies of the prescribed block. `PairRemoval.prescribed` realizes the smaller multiset and uses the same fibre counts and split degree-zero boundary argument as `PairRemoval.proper`. The result has one general linear factor with the specified label. Self-duality turns it into a presentation.

`TensorCatalog.dual_involutive` supplies the injectivity hypothesis given the tensor catalogue and packet coordinates. Twice applying the dual trace identity composes the original character with an inner automorphism. Cyclicity of matrix trace and separation by the block characters give the involution.

## Arthur representatives

If there is no repeated self-dual block, every general linear factor of any proper induction fails to be self-dual. Since good types are fixed by conjugate duality, the placement then has no new good slots. `ProperInduction.keep_surjective` proves surjectivity of the embedding of residual slots. Evaluating at these slots proves `ProperInduction.pad_arthur`, an equality of the Arthur elements before passage to the component quotient. The general quotient identity is `ProperInduction.shift` in [ResidualInductionProof](ResidualInductionProof.md).
