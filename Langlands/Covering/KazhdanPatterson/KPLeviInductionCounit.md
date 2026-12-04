# Evaluation and central scalars on a covered Levi induction

`Aubert.General.normalizedInduction_smul_of_commute` concerns a semidirect
decomposition `P = M ⋉ U` of a closed subgroup of a locally compact
nonarchimedean group `G`, with `U` closed. Let `z ∈ M` commute with every
element of `G`, and let `z` act on a smooth representation `A` of `M` by the
scalar `a`. Then `z` acts by `a` on the normalized induction of `A`. Right
translation by `z` equals left translation, which is the inducing action times
the half modulus, and the half modulus of a central element is one
(`closedHalfCharacter_eq_one_of_mem_center`).

The rest of the file concerns covers of `GL_r(F)` over a nonarchimedean local
field `F`, by a central cocycle with values in `μ_n(F)`, with `n` nonzero in `F`
and the topology of an open local splitting. Let `I ⊆ J` be root subsets.
`kpLeviInduction_smul_of_commute` is the corresponding statement for the
relative normalized induction `kpLeviInduction` from the covered standard Levi
`M̃_I` to `M̃_J`. An element `y` of `M̃_I` commuting with every element of `M̃_J`
acts on the induction of `X` by the scalar by which it acts on `X`.

`kpLeviFirstAdjunction_counit_surjective` states that the counit of the first
adjunction `kpLeviFirstAdjunction`, from the Jacquet module of the induction of
`A` back to `A`, is surjective. In the model of the adjunction the counit sends
the class of a function to its value at the identity. Evaluation at the
identity is surjective on the normalized induction
(`normalizedInduction_eval_surjective`), using continuity of the Levi
projection.
