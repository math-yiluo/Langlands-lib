# The corrected coefficient in Waldspurger (21)

`Langlands.Endoscopy.Weighted.descentCoefficient` proves
[`DescentCoefficientStatement`](DescentCoefficient.md). For the annihilators
$K_i$ of the two character lattices $S_i$ and a common subgroup $D$ of
finite index in both, the result is

$$
 [K_2:D]^{-1}[K_1:D]=[S_1:S_2]^{-1}=\rho.\mathrm{coefficient}(M).
$$

The order on the left comes from (20) and the two kernel descriptions on
p. 170 of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§6.3. The inverse in the middle follows his *Errata* §1, which corrects
the first equality on p. 171 and the definition of the coefficient on
p. 140, preserving (21) on p. 172.

## Transport on the sum

Put $U=S_1+S_2$ and write $T_i$ for the projected coroot lattices
`M.S₁` and `M.S₂`. The hypotheses identify $T_i$ with the images under
$e$ of the subgroups $S_i$ viewed inside $U$. For each ordering of the
two indices, `AddSubgroup.relIndex_map_map_of_injective` removes the map
$e$ and `AddSubgroup.relIndex_addSubgroupOf` removes the restriction to
$U$. Thus

$$
 [T_j:T_i\cap T_j]=[S_j:S_i\cap S_j]\qquad ((i,j)=(1,2),(2,1)).
$$

Only the injection on $U$ is needed. The left indices are nonzero by
commensurability from [`corootOrbit`](../Nonstandard/CorootOrbitProof.md).
Since Mathlib encodes an infinite index by zero, the equalities give
commensurability of $S_1,S_2$ as well. They also identify the two ratios
`relativeIndex S₁ S₂` and `relativeIndex M.S₁ M.S₂`.

## From the dual ratio to the summands

With $i_k=[K_k:D]$, the proof chains the three equalities in
[`annihilatorIndex`](../Nonstandard/AnnihilatorIndexProof.md) to obtain

$$
 i_2^{-1}i_1=i_1/i_2=[S_2:S_1]=[S_1:S_2]^{-1}.
$$

Transporting the last index gives $[T_1:T_2]^{-1}$, which `corootOrbit`
identifies with $c=\rho.\mathrm{coefficient}(M)$. For real $c_I,c_J$
satisfying (20) with $c_J\ne0$, `div_eq_iff` now gives $c_I=c\,c_J$.
After casting into $\mathbb C$ the proof factors out the nonzero $c_J$
and cancels it on both sides. This gives precisely

$$
 c_I s_2=c_J s_1\quad\Longleftrightarrow\quad s_1=c\,s_2.
$$

The second stable value occurs in the $I$ summand as on pp. 172–173.
Neither stable value needs to be nonzero. The lattice identification and
the real ratio in (20) are inputs to this argument.

## Sources

* `waldspurger-2009-twisted-weighted-fl`, §6.3, pp. 170–173, (20)–(21)
  and the comparison of the summands. PDF SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`.
* `waldspurger-2009-errata-pondere-tordu`, 3 November 2009, §1, p. 1.
  PDF SHA-256
  `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`.
