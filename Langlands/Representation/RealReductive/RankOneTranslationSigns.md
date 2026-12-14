# Signs of translated compact Cartan parameters in split rank at most one

Let $t$ be a compact Cartan with positive system $\Delta$. Suppose $\lambda$
and $\lambda+\mu$ are imaginary on $t$ and dominant for $\Delta$. Let $D$
be finite-dimensional Cartan trace data for a Hilbert representation $F$
with lowest weight $-\mu$. The forms `D.complexWeight` are the complex-linear
extensions of its weights. `D.weight_complex` identifies the simultaneous
eigenvectors in the canonical Harish-Chandra module via the equivalence
with the finite-dimensional representation space.

## Comparing the two evaluations

The character of a complexified parameter agrees with its compact Cartan
character by the two character identities in exponential chart coordinates.
If $\lambda-\eta_i$ has the character of $\lambda+\mu$, where $\eta_i$ is
a weight of $F$, choose a Weyl element $s$ taking the former to the latter.
The weight permutation theorem gives $s\eta_i=\eta_j$, hence
$s\lambda=\lambda+\mu+\eta_j$. The character of this sum is the character
of $\lambda$. Thus `eq_lowest_of_tensorCentralCharacter_eq` forces $j$ to be
the lowest index and $s\lambda=\lambda$. Taking the inverse gives the common
Weyl element in `D.exists_common_weyl`.

For any common Weyl translate of the two dominant forms, the real parts of
the evaluations on a real multiple of a normalized coroot have nonnegative
product. Indeed `IsCompactCorootTransport.weyl` reduces both evaluations to
one compact root. Either it or its negative belongs to $\Delta$, so both
root pairings are weakly of the same sign. The common real multiplier and
coroot normalization contribute a square. This proves
`nonneg_mul_re_of_dominant`. On a Cartan satisfying `HasSplitCorootLines`,
its image lemma then gives `D.hasTranslationSignComparison` by strict
positivity of the source evaluation.

## Translation and unitarity

Suppose the group is of inner type and split rank at most one. Let $X$ be
an admissible finitely generated Harish-Chandra module of scalar character
at $\lambda+\mu$ satisfying `HasStrictCoinvariants`. If the translation by
$F$ at $\lambda$ has the corresponding scalar character, `D.hasWeakCoinvariantsAt`
gives the weak quotient bound for every minimal parabolic pair. It chooses
the Cartan by `exists_hasSplitCorootLines` and applies
`GKModule.hasWeakCoinvariantsAt_translation` with the sign comparison.

Assume further that the zero group equals the full group, the weights of
$F$ satisfy `HasPositiveRootShiftWeights` from $-\mu$, the lowest weight
space is a line, and the translation is irreducible. Then
`D.isUnitarizable_translation` obtains the scalar character from
`hasSpecifiedInfinitesimalCharacter_compactCartanTranslation` and
admissibility by tensoring and taking the generalized block. Choose a
minimal parabolic pair and apply `GKModule.isUnitarizable_of_weakCoinvariantsAt`
to get the invariant positive form.
