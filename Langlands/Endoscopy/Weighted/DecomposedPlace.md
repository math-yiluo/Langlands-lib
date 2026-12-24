# Auxiliary comparison at a decomposition subgroup

`RootInduction.LocalData.DecomposedPlace` gives the local models needed for
one factor in the removal of places in Halleck-Dubé, §16.4, in particular
Lemmas 16.17 and 16.22. It uses the global weight of Definition 16.9 and
Remark 16.10. The retained data determine the top and proper Levi rows.
The new place has a finite unramified quotient $\Delta$ acting through
$f\colon\Delta\to\Gamma$. For each row the model uses the restricted
action. `decomposedPlace_nonempty` applies `localModelInputs` to the
ordinary datum and `atPlace_nonempty` to each induced datum, with the
restricted Levi directions. It uses the prime-to-order assumptions for
the Weyl group and the finite groups.

The ordinary class coefficient $\chi$ is a parameter of the calculations.
`IsCharacter` specifies the separate inverse-parameter evaluation in every
ordinary chart. Its uniqueness follows by taking a chart over one toral
representative. Existence of this character is outside this calculation.
The induced integrals use coefficient one. `Represents` requires equality
of the measured blocks with the degree-scaled projected local blocks,
including all the proper Levi rows.

`comparison_of_leviUnit` and `comparison_of_transverse` produce a represented
auxiliary factor with `Auxiliary.Comparison`. Both assume `CommonMass`,
which requires the unweighted local integrals in every row to have one
nonzero value. For a transverse pair, `CommonMoment` requires agreement
of the first moments on the rows containing the root. Each local root Levi
integral is divided by its own local projected length. The proofs choose
Levi blocks from the corresponding global height formulas in each system.
The unit case uses the constant comparison. In the transverse case all
surviving segments have the same global direction in the common frame
and the same first moment multiplied by the degree. This supplies the
segment comparison, including the constant rows omitting the pair.

`comparison_of_orders` applies these two results to an integral regular
parameter under the stated product-order dichotomy. Order zero on the
complement gives unit values there. For order zero on the Levi and order
two on the complement, the coarser local orbit gives unramifiedness of
the toral values. The transverse pair criterion and the rationality of its
root value then permit the first moment test to be restricted to a base
field value of order one. The order dichotomy and the scalar tests remain
hypotheses. No ellipticity of the local restriction is used.
