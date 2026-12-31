# Passage from chamber comparisons to twisted descent

`descentFromBlocks` proves `DescentFromBlocksStatement`. Its conclusion
is conditional on the analytic comparison and character statements
specified in that module.

## Obtaining compressions

The auxiliary lemma `Compression.uniform_level` assumes twisted
induction and block regularity. Choose a subgroup of bi-invariance
of the test inside the compact subgroup of the base parabolic. At
this level take the same block for all twists of a fixed inducing
representation. The Hecke action lands in the fixed vectors, also
after precomposition with the twisted origin. On the compact subgroup
the action agrees with the action at zero. The restriction
identification at zero is the identity by uniqueness, since composing
each identification with it preserves the restriction. Thus the fixed
vectors are right invariant sections at the chosen level and belong
to the image of the block. A left inverse of its inclusion gives the
required factorization. Uniqueness of normalized induction makes
this work for every choice of induction data. This lemma concerns
existence of the factorization alone. `compares_of_raw` gives the
special case of comparison by equality near the origin.

## Recovering the weighted trace

For a compression with inclusion $i$ and factorization $iU$ of the
integrated action, the full weight $W$ satisfies $Wi=iW_D$ by
`IsWeight`. The finite-rank trace of $iUW$ is the ordinary trace of
$UWi=UiW_D$ on the block. Cyclicity gives $\operatorname{tr}(W_D Ui)$,
which proves `Compression.value_eq`. This step holds also at a
singular parameter.

On the regular set, `regularWeight` gives the operator chamber germ
and its weighted limit. To obtain a scalar family germ, compose with
a continuous linear form and multiply by one smooth bump for all
chambers. Choose its support inside a closed ball on which smoothness
and the wall identities hold. Outside that ball the functions vanish
locally. The bump equals one near zero. Taking the trace pairing
$W\mapsto\operatorname{tr}(WUi)$ yields `Compression.raw_germ`.

For `Compression.hasWeight_of_compares`, applying each $l_i$ to the
operator limit gives the scalar limit $l_i(W_D)$, since linear forms
commute with the finite weighted sum. `HasWeight.correct_of_deriv_zero`
preserves this limit for the product of root factors. The multipliers
$p_i$ can be taken outside the chamber sum. Continuity at zero and
the finite sum rule give $\sum_i p_i(0)l_i(W_D)$, which is the trace
pairing by the normalization in `Compares`. Equality near zero on
the chambers suffices throughout.

## The shared germ and the determinant

On the dense set supplied by `Blocks`, use the raw trace of the
compression for induction from $\tilde N$ to $\tilde G$ as the scalar
family. The comparison on $b$ gives its induced weight. On each
contributing face, `leviWeights` gives the relative limit. Uniqueness
identifies it with the compressed weight for the face test. In both
cases `value_eq` identifies the result with the desired distribution
evaluated on the test.

`DescentGeometry.determinant_sum` uses the descent clause of
`leviWeights` and uniqueness of the induced limit. The generic
displacement selects precisely the prescribed faces at nonzero
determinant. All other summands vanish. The induced side is continuous
in $\nu$ by the global Laurent fraction in `Blocks`, since every phase
is continuous and the denominator has no zeros. The face terms are
continuous by `RationalWeightedCharacterStatement`. The equality set
is closed and contains the dense set, giving the formula everywhere.

## Existence and choice of representatives

`parabolicTest` gives compact smooth tests for the normalized constant
terms. For each intermediate Levi, the weighted family exists by the
character theorem or by central vanishing. The normalized induction
exists by `TwistedInductionStatement` in the admissible case and by
central vanishing otherwise.

The weighted distribution at zero factors linearly through the
ordinary twisted trace by `VirtualWeightedStatement` in the admissible
case for $\tilde M$. In the excluded case the zero linear map works.
The trace at twist zero equals the untwisted parameter value by the
height multiplier formula, since every phase there is one. Hence any
two realizations of the prescribed induction have equal weighted
distributions at zero.

If $\tilde N$ fails central admissibility, the induced traces and the
face distributions vanish. A representation on the zero module
realizes these traces. It is admissible and of finite length, has an
invariant positive form, and has no irreducible subquotient. Linearity
then gives the vanishing for every realizing family. The zero chamber
family on the entire torus supplies the common germ in this case.
