# Evaluation of the unrestricted restriction columns

In the rearrangement of James Arthur, *A stable trace formula I*, §10,
pp. 139–140, the distributions at the original places are evaluated by
transfer and Levi constant terms. This construction uses the basis
transfer of §5, including (5.3). It works on potential product and flag
indices before any restriction to the support of the global coefficients.

`Enlargement.indexFactors_stable` treats a residual index. Its chosen
product is in the stable subset at the enlarged places. Given a stably
null test at the original places, tensor it with a test on which the
second factor is nonzero. Stable tensoring and the product evaluation
then force the first factor to vanish on the original test. This argument
uses no nonvanishing condition on the global coefficient.

`StableLevel.indexVector` is the projection of the full-group factor or
the induced distribution from a proper Levi. Its coordinates in the
extended basis are the restriction column. For a residual index, stability
follows from the preceding calculation by stable projection or stable
induction. `ConstantTerms.index_eval` evaluates the vector on a test by
using the projected factor or the corresponding Levi constant term. A
factor outside the indicated part gives zero. The proper Levi calculation
uses both directions of the support conditions for induction.

`IdentityAuxiliaries.flagVector` projects the auxiliary residual vector,
or takes the original vector in the distinguished case. `repr_flagVector`
uses the fibre sum for projection, retaining all indices with the same
image. Under the matching, support, stable span and stability hypotheses
of `TestLaws`, `Matched.index_eval` proves the evaluation formula. In the
auxiliary case stability of the residual vector permits evaluation on the
matched test before taking its Levi constant term. In the distinguished
case the original test suffices.
