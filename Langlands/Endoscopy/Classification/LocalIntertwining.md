# Local intertwining relations on a common packet table

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.1–1.2 pp. 16–17, §§1.5–1.6 pp. 20–23 and §1.10 pp. 29–33, particularly the two equations on p. 31. The definitions specialize the [packet table](LocalPackets.md) to the intertwining part of the local assertions. All packets in the formulas belong to one table `B`, with transfers `D` and operator data `R`.

## Presentations and representatives

For a key `x`, `B.Presentation x` records the residual key $x_0$ in the same family and an ordered list of irreducible block classes $b_1,\ldots,b_t$, starting at the residual end. Lean uses `Fin t` starting at zero. Each block is conjugate self-dual. The standard degree increases by $2\sum_i\dim b_i$ from the residual degree. The equality of multisets is

$$\psi=\psi_0+\sum_i b_i+\sum_i{}^c b_i^\vee.$$

The [split even boundary convention](StandardDegree.md) applies. When $t=0$ the residual key must equal `x`, and `Presentation.whole` exhibits this case at every key. The equivalence `places` identifies the target good occurrences with the disjoint union of the residual good occurrences and **two** places for each new good block. Its two block equations check the labels. In particular repeated blocks have distinct places. The predicates range over all such presentations, without a separately supplied set of permissible decompositions.

`p.Weyl` consists of the flips $\epsilon_i$ and a permutation preserving the GL block classes. `p.Word` also records a representative $s_0$ in the free residual coordinate space. By the description of the normalizer on pp. 29–30 the representative to use at the target is

$$s_u=\operatorname{pad}(s_0)+\sum_{i\text{ good}}\epsilon_i e_{i,\mathrm{false}}.$$

`component` uses the first of the two places for the flipped block. Both places give the same generator after quotienting by the equal-block relations. The separate places matter before the quotient, for instance in making an endoscopic split. The operator uses the image of $s_0$ in `family.Full`. The test and pairing definitions allow representatives outside the determinant kernel for full even orthogonal groups. The words give coordinates for the comparisons, with no assertion constructing an isomorphism of normalizer groups.

## The actual operator and tests

`GeneralLinear` fixes the GL group by dimension and the GL representation by block class. `inducing` forms the external tensor product of these fixed representations and the residual class using `FiniteTensor.external` and `Induction.BinaryTensor.external`. Thus the product coordinates follow the block indices, with the innermost factor first. `ParabolicModel` supplies a closed subgroup $P$, a continuous Levi projection and section and a smooth normalizing character. `ind` inflates this tensor product and applies `Induction.normalizedSmoothInduced`. A `Lift` gives $w$ and its conjugation action on the Levi.

For each occurring residual class $c$, `normalized` goes from this induction to that from the Weyl translate. `extension` identifies the translated inducing representation with the original one as on p. 30. The extension includes the pairing normalization. `Operator.selfMap` applies it to the values after the normalized intertwiner, exactly once. The extension is supplied for every occurring inducing class as in §1.10, including full orthogonal groups. A comparison after restriction to connected groups would separately have to account for any classes moved by the Weyl action.

Write $d_G$ for `Kind.index`, equal to two for the even orthogonal row and one otherwise. At the formal even degree-zero endpoint this uses the same row convention as `Spectrum.distribution`. For a full Schwartz–Bruhat test $f$, `value` uses the specified Haar measure and the admissibility field to evaluate

$$d_G^{-1}\sum_{j\in\mathrm{Occ}(x_0)}\operatorname{tr}\bigl(I_{c_j}(f)\circ T_{u,c_j}\bigr),\qquad c_j=[\pi_{0,j}].$$

Here $T$ is `selfMap`. This is the order in `BaseChange.twistedDistribution`. Finite-rank cyclicity (`FiniteRankEnd.trace_comp_of_hasNoetherianRange`) permits the order $T\circ I(f)$ printed on p. 31. Repeated occurrences of the same residual class contribute repeatedly with the same operator.

## Four predicates

`p.Counts` uses [InductionData](../Packet/InductionStatement.md). Each **class** has a finite summand list. A packet occurrence corresponds to a residual **occurrence** and a marked summand of its class. `Realizes` requires an actual direct sum splitting in the induction for every occurring class by intertwining inclusions and projections, with retraction, orthogonality and sum of projections equal to the identity. It also requires agreement of the target pairing on padded representatives with the residual pairing for the corresponding occurrence, as on p. 31. `Compatible` requires such witnesses in every presentation. These are conditions on the input data, external to `Operators`.

* `ALIR` requires compatibility and the distribution equality for every presentation and word. It uses the packet expression `Spectrum.distribution` at $s_u+s_\psi$ on all full tests, the expression in Lemma 1.10.2 and the distribution interpretation of Corollary 1.10.7. On `Spectrum.Support` it also asks for equality with the ordered endoscopic product on every matching pair at that representative, with exactly the transfers `D.E` used by ECR2. There is no assumption that every test has a decomposable match. The full packet expression specifies the comparison even where there is no matching pair.
* `Scalar` requires realizing witnesses for which $T_{u,c}\iota(y)=\langle s_u,\pi\rangle_\psi\iota(y)$ for every marked occurrence, every intertwining map from its irreducible model into the induction and every vector. This checks every embedded copy, since a nonzero map from an irreducible is injective. The scalar uses the unshifted component.
* `InductionFree` asks for realizing witnesses with injective label map within each occurring class's summand list.
* `Disjoint` asks for realizing witnesses whose summand labels are disjoint across inequivalent occurring inducing classes. Neither counting condition demands distinct residual labels across occurrences.

The four clauses impose no unitarity hypothesis on the target members. No implication between the two intertwining relations is built into these definitions.

## Realization obligations

These are predicates on specified objects. An application must identify the catalog blocks, their parities and duals and the decompositions with the actual parameters. It must supply the classical groups, the GL correspondence for the blocks, and the standard parabolic coordinates (including the identity parabolic), half modulus and Weyl lifts of the indicated signed permutations. The analytic inputs include admissibility, the §1.7 normalized maps, and the extensions with the twisted endoscopic normalization on p. 30. The fields give maps of the required types and the conjugation and equivariance equations. They do not verify the choices of pinning, modulus or analytic normalizations. The matching predicates of `D` must realize the prescribed orbital integral comparisons. These obligations are separate from satisfying any of the four predicates and from the construction of packets.
