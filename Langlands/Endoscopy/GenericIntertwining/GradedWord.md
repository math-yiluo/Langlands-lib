# Regrouping the coefficients of a Weyl word

AGIKMS, arXiv:2410.13504v3, §2.6, pp. 49–54, discusses the reduction of the principal series calculation to rank one. The scalar for a maximal parabolic uses one gamma factor for each grade. A word of simple reflections can contribute several factors to the same grade.

`ShahidiStep` records the local inversion fields through `line`, the list of local grades, and the positive integer $k$ such that the local parameter is $ks$ when the maximal parameter is $s$. `coefficient` uses this local variable. In `pieces` the same functions receive weights $ik$ for local weights $i$, by `ShahidiGrade.eval_regrade`. For a word `l`, `grouped l w` takes the product of the functions of each resulting weight requested by `w`.

`ShahidiGrade.prod_collect` assumes that the requested weights are distinct and include all occurring weights. They can include an absent weight, which contributes one. Inserting a gamma function into the list changes just the factor at its own weight. Induction on the list thus preserves the total product, including multiplicities and zeros.

`ShahidiStep.product` also assumes that the inversion fields of the full lift are a permutation of the concatenation of the local inversion fields. Their Weyl constants therefore multiply, and the regraded product equals the product of local coefficients. `comparison` combines this with `Lift.HasReduction.coefficient` for the unnormalized integral and the two functionals on the actual induced spaces. Only the scalar calculation uses commutativity. The reduction keeps the ordered lifts, measures and identifications of the intermediate spaces.

In (S1′) each step uses the lift for the opposite pinning and the conjugate character for all of its factors. The elementary functions and strip equations for the two nonarchimedean shapes are given in `MonomialSplit` and `MonomialUnitary`. Applying the product requires an integral reduction with the stated local coefficients and a verification of the weights and inversion fields. The result makes no assertion of a global functional equation or a comparison with the parameter of an arbitrary generic representation.
