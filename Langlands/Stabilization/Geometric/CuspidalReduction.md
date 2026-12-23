# Reduction of parabolic contributions to one Levi orbit

James Arthur, *A stable trace formula III. Proof of the main theorems*, §2, pp. 22–26, passes from (2.6) and (2.7) to the two expressions in Lemma 2.3. `ParabolicTerms.sub_par_reduction` and `ParabolicTerms.stablePar_reduction` carry out the reduction for a product $p(g)$ under explicit splitting, comparison, geometric and finiteness hypotheses. `auxiliarySum` is the stable inner sum at one global Levi, including $\iota(M,M')$ for every global auxiliary datum and its own stable coefficient family. The set of distinguished places may depend on that datum.

## Eliminating other orbits

The local tests of `CuspidalFamily` have constant terms at local Levi classes. Its `spaces` are the `cuspidal` submodules of `Ordinary.TestRestrictions`. The input `AtTwo` uses two distinct indices of the full set $V$. `Factors` expresses the ordinary value at the localization of $L$ by a linear functional on its constant term. In the stable case this functional can include transfer to an auxiliary group followed by stable evaluation.

Fix a Levi $L$ outside the orbit of $M$ and a distinguished place $v$. If the containment test fails everywhere, one of the two cuspidal places differs from $v$. The corresponding constant term vanishes, killing the complementary product. Otherwise `LeviPositions.reflect` supplies a conjugate $N$ of $M$ with $a_L\le a_N$. Injectivity of the indexing by Levi spaces makes this inclusion strict. The dimension is constant on the orbit, and subtracting the dimension of the common central space gives
$$
  \operatorname{relativeRank}(L)<\operatorname{relativeRank}(M).
$$
Thus `LowerComparison` applies only at a strictly lower rank, corresponding to (1.3). For the invariant difference and the auxiliary terms it kills the weighted factor. In the principal stable case the unstable place $u$ kills the weighted factor if $v=u$ and an ordinary factor otherwise.

## Remaining terms

The reductions start from the binary inputs through `sub_par_split` and `stablePar_split`. The proper ambient comparisons there correspond to (1.2), and the equality of the proper Levi coefficients in the difference corresponds to (1.4). The preceding argument kills every term outside the orbit. Given invariance of the complete inner sum on the orbit and the subgroup order identifications, `orbit_weight` gives the reciprocal relative Weyl order. `LocalComparison.omitted` then applies the archimedean comparison and the finite-place descent calculation to leave `distinguished V` for the map of the chosen component of the actual Levi embedding. The complementary products still run over all other places of $V$.

The results require the geometric identifications in `LeviPositions` and `OrbitOrders`, including reflection of local containment into the global Levi arrangement. They do not establish this reflection for general groups. They also require the indicated identities on the full distribution bases, lower comparisons, support, orbit invariance, compatible descent data and surjectivity of the relative maps. The principal unstable place enters through the block and local hypotheses. The results concern individual products satisfying these inputs. Extending to a space spanned by products requires separate linearity and spanning arguments.
