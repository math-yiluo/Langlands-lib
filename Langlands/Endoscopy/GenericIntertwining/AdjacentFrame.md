# Adjacent analytic tests for a classical frame

This is a reduction for the nonarchimedean specialization in AGIKMS v3,
§1.7 and Theorem 1.8.1. It uses the length-additive factorization pattern
of AGIKMS §2.3. The opposite products and reflected pairings are independent
inputs motivated by Arthur (2013), §2.3, (2.3.8)–(2.3.10), under the
hypotheses of Proposition 2.3.1.

## Detecting the first separating Levi

The distance is `chamberDistance`, the natural cardinal of the set of
separating root Levi subgroups. Under `ChamberDistance` every such set is
finite. Otherwise the natural cardinal is zero, which forces equal
endpoints and hence an empty set. Let the path from $P$ to $R$ start at
an adjacent $Q$ with $d(P,R)=1+d(Q,R)$. The unique root Levi separating
$P,Q$ must separate $P,R$. If it did not, every Levi separating $P,R$
would separate $Q,R$, contradicting the distance formula.

`WeightPartition.mem_iff` applies the frame partition to a function equal
to zero at a chosen weight and one elsewhere. The two products vanish
simultaneously. Thus a weight lost from $P$ to $R$ occurs in the source
weights for at least one separating root Levi, and conversely. In
particular every weight lost on the first step is lost from $P$ to $R$.
`WeightPartition.between` concludes that every weight positive at both
ends stays positive at $Q$.

## Specializing the operators

`PairAssembly.WeylWeights.WallTests` requires signed chambers, the chamber
distance laws, generic diagonal and length-additive factorizations of
the original unnormalized entries, and two tests for adjacent chambers.
One test compares their composition on a dense open set with `wallProduct`,
the product of paired rank-one factors over the forward separating weights.
The other compares Euler moduli and epsilon ratios for these weights and
their negatives.

`WallTests.plancherel` uses `between` in both directions to split the
product of opposite normalizers. The adjacent scalar is identified by
negation of separating weights. Gallery induction gives the Plancherel
comparison for every pair. `WallTests.pairs` traces each separating weight
to a step where it is lost. `WallTests.toReflectedLine` uses the reflected
adjunction induction with the height pictures of the unramified line.
Consequently `ReflectedLine.exists_value`, `.ordinary` and `.projected`
apply with adjunction tested only on accumulating sets for adjacent pairs.
The real direction, heights, meromorphic entries on the whole frame,
injective inner product models and the indicated geometric and adjacent
tests remain inputs. The two Whittaker equations still require their
respective Jacquet, measure and inversion-coefficient data.
