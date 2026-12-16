# Support at the inducing split rank

`HasEqualRankCartanSupport` is a condition on a function on the zero group.
Among the θ-stable Cartans of the same split rank as a fixed Cartan
$\mathfrak h$, its regular values must vanish outside the conjugacy class
of $\mathfrak h$.

`hasEqualRankCartanSupport_of_induction` proves the condition for the
regular character of a basic normalized induction, with trivial ambient
split character and full zero group, when the inducing parabolic is attached
to $\mathfrak h$. The group is connected and satisfies the connected real
points hypothesis. The proof uses the pointwise formula
`inducedCartanCharacter_eq_sum`. Every index gives a conjugator taking the
regular element into the Levi. At equal split rank,
`splitRank_le_and_conj_of_conj_mem_levi` then gives a conjugacy of Cartans.
Thus on a different class the sum is empty, and the regular discriminant
factor cancels.

For the Cayley comparison, `splitRank_eq_one_of_inverse_compact` computes
the rank of a Cartan with compact inverse by the dimension drop in
`finrank_inverseCayleyCartan_splitPart`. Take such a test Cartan
$\mathfrak b$ outside the class of a given split rank one Cartan
$\mathfrak h$. Suppose two limit characters are adjacent on the compact
inverse of $\mathfrak b$ at a root whose kernel is the compact part of
$\mathfrak h$. Compare their sum with a character satisfying the support
condition, assuming the two sides vanish on the regular compact Cartan.

`vanishesOnRegularCartan_of_not_conj` proves that the difference vanishes
on the whole regular part of $\mathfrak b$. The support condition and
`adjacentLimitWall_zero_of_not_conj` give separate vanishing on positive
wall tubes. To apply `eq_add_of_hasAdjacentWallValues` we use
`exists_adjacent_positiveSystems` at the inverse Cayley root of the test
Cartan. The two chambers used for density may therefore differ from the
chambers specifying the limits.
