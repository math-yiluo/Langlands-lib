# Uniqueness of a discrete presentation and paired examples

`discreteRange` proves `DiscreteRangeStatement`. The distinction between discrete and paired data and the determinant index come from the group tests described in `DiscreteRange`, following Arthur §1.4 pp. 33–35 and Theorem 1.5.2 p. 46, and Mok §2.4 pp. 23–27 and Theorem 2.5.2 pp. 33–35.

The block map of `CuspidalEmbedding` is injective. Equality of its images gives equality of the ranks and Arthur lengths, after which rankwise injectivity recovers the labels. Mapping the finite support thus preserves absence of repetitions. Every mapped block is fixed by duality, giving ellipticity. For two presentations of one parameter, project their parameter equalities to the underlying multisets. Injectivity of multiset map recovers the same support, and proof irrelevance identifies the presentations.

Case distinctions on admissibility and properness give the partition. The nonellipticity clause of properness ensures disjointness. Both values of the copy formula are positive. A submultiset containing two copies of a block would inherit absence of repetitions, a contradiction. A nonfixed individual block contradicts the other half of ellipticity.

`Source.pairedParameter` constructs a self-dual linear parameter from $b$ and $b^\vee$. Duality interchanges the two terms and preserves degree. `Source.paired_proper` proves properness whenever the empty residual sum fits. Indeed, ellipticity would fix the first term and so repeat it. Removing the singleton $b$ and its dual leaves that empty residual sum. This covers both a repeated fixed block and a pair of distinct exchanged blocks.

`even_target_examples` uses a rank-one fixed class at degree four. The singleton of length four and the two blocks of lengths one and three both sum to four. The first gives two copies in the outer formula, the second just one because the first block has odd degree. This checks the arithmetic rule on block sets. It does not assert that both sets pass a given seed test or occur in a spectrum.
