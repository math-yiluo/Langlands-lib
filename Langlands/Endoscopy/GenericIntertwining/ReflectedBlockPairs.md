# Reflection of the factors across one wall

This is an internal reduction for the scalar in Arthur's normalization
(2.3.8). `ArthurNormalization.ReflectedBlockPairs` asks that the
Weil–Deligne pairs indexed by $\beta$ and $-\beta$ satisfy `ReflectedPair`
for every nonzero restricted coroot $\beta$. The local factor conventions
and continuity proofs are fixed throughout.

## From block duality to reflection

Over the base extension, `ReflectedBlockPairs.of_dual` uses two inputs.
The first is a conjugate-linear equivalence from each such pair to its
dual. The second identifies that dual linearly with the pair at the
opposite weight, for differences of standard weights. To apply the
second input, lift the restricted coroot to a coroot, write the latter
as a difference by `exists_sub_of_mem_coroots`, and restrict both
standard weights. The two equivalences give `ReflectedPair` by
`ReflectedPair.of_conjugateDual`.

`BlockPairs.reflected` and `UnitaryBlockPairs.reflected` obtain the
second input from `padicBlockDuality` and `unitaryBlockDuality`,
respectively. For a nonzero standard weight, the opposite standard
block is required to represent the dual class in the classical case and
the conjugate-dual class in the unitary case. In the opposite-weight
case of block duality, nonvanishing follows since the difference is
nonzero. The conjugate-linear equivalences for the resulting pairs
remain hypotheses in both theorems.

## From reflection to adjoint tests

Suppose the parabolics $P,Q$ have exactly one separating Levi $T$ and
negation exchanges the two sets of weights for $T$. For coordinatewise
imaginary $s$, `ReflectedBlockPairs.norm_adjacent` proves
$$
  \lVert r(s,Q,P)\rVert = \lVert r(s,P,Q)\rVert .
$$
Swapping the parabolics preserves the separating Levi, so both products
reduce to the factor for $T$. Reindex the finite product by negation.
Each weight in it is a nonzero restricted coroot. The block exponent at
$-\beta$ is the complex conjugate of the exponent at $\beta$, since
the coefficients are integral and $\overline{s_i}=-s_i$. The equality
of individual norms is `ReflectedPair.norm_rankOneFactor`.

`ReflectedBlockPairs.adjacentLineTests` assumes the opposite-weight
condition for each such wall, smooth inducing data with an invariant
positive form, height data, meromorphy and the Plancherel return
identity. For a nonempty coordinate type it also assumes paired
integral formulas on a nonempty open set for each adjacent pair.
The return identity supplies the first part of `AdjacentLineTests`.
For the second part, take the compact restriction space for both
parabolics and use normalized Haar measure on the compact open subgroup.
`ReflectedCompactPair.of_paired` and `ReflectedCompactPair.dense_adjointTests`
reduce the assertion to scalar norm comparisons along lines. Distance
one gives the singleton separating set. For imaginary $t$ and real
direction $a$, every $t+ix a$ with $x$ real is imaginary. Thus the
preceding norm comparison holds frequently as $x$ approaches zero
through nonzero values, in fact for every real direction.
