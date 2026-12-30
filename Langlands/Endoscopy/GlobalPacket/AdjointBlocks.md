# Coordinates for the discrete adjoint comparison

`GlobalPacket.Adjoint.Model` links [Blocks](Blocks.md) to a [StandardModel.ParameterImage.AdjointBasis](../../Stabilization/StandardModel/AdjointSign.md). Its hypotheses describe a choice of coordinates **before** tests on root numbers or component representatives. This is a conditional formulation of the block decomposition used in Arthur §4.6 and Mok §5.8. It does not assert that an arbitrary parameter image, or every choice of basis on one, carries such data.

## Geometric inputs

Write $i=(\mu_i,d_i)$, $m_i=\deg\mu_i$. The projections `proj i` on the standard summands are pairwise orthogonal idempotents with sum one. In the doubled unitary model the same block index includes its companion in the second copy. `Model.Lift x g` says that the centralizer element and its inverse act on the respective sides by $(-1)^{x_i}$. `Presents` asks for lifts on the allowed vectors and coverage of the actual component group after projection. It makes no injectivity assertion.

A column $(k,a)$ chooses one multiplicity coordinate of an adjoint factor $\lambda_k\otimes\sigma_k\otimes\nu_k$. Its matrix vectors for every parameter and plane index lie in the sum of the two corners $(i,j)$ and $(j,i)$ recorded by `cell`. Equal corners are allowed. This condition is on vectors themselves, leaving the action of $\lambda_k$ to be calculated. The column convention permits multiple copies in one multiplicity space.

Orient mixed pairs with $d_i$ odd and $d_j$ even. On the plane representation of dimension $n$, the central element $-1$ acts as $-1$ exactly for even $n$. `parity` records the tensor parity rule, since all weights in a product have parity $d_i+d_j$ and $n-1$ is the highest weight of a summand. Thus columns on the diagonal or between lengths of like parity have odd plane dimension. No simplicity of a whole same-parity Rankin–Selberg representation is required.

`TensorWeights` gives the equality of the multisets of torus weights on a mixed pair, after factoring out its common simple parameter representation. The weights in dimension $n$ are $n-1-2a$ for $0\le a<n$. On the tensor product they are sums of two such weights. This is the character identity underlying the [Clebsch–Gordan decomposition](../../Stabilization/StandardModel/ArthurTensor.md). The equivalence is between **individual weight lines**, including all repetitions. The number of summands is left to be calculated. Only mixed rectangles require this input.

## Source representations and analytic inputs

`Model.Rectangles` identifies each mixed column's parameter factor up to linear intertwining (`Realizes`). The two choices of `rankin` use different representations.

* `OrdinaryData` gives the self-dual matrices of the cuspidal labels. The bilinear form has sign equal to the common total sign times $(-1)^{d_i-1}$. The rectangle acts by $X\mapsto g_i X {}^t g_j$.
* `UnitaryData` uses an index-two subgroup, a lift $t$ of its other coset, and the two coordinates of [UnitaryPairs.Block](../../Stabilization/StandardModel/UnitaryPairs.md). The conjugate-dual matrix has transpose sign $\kappa(-1)^{N-1}(-1)^{d_i-1}$ with the $g_i(t^2)$ correction. There is no order-two assumption on $t$. The action `UnitaryPairs.act` on opposite rectangles interchanges them off the subgroup. In the induction description the first rectangle on the subgroup acts by $g_i(h) X {}^t g_j(tht^{-1})$. This is the second conjugated factor of Mok (5.8.4–5). The sign in the interchange has square one.

The matrices and the automorphic presentations are linked for the computation by the explicit `Compatible` hypotheses. For every mixed pair and realization of its rectangle one supplies its symplectic type and local epsilon comparison with [SourcePairs](SourcePairs.md). Arthur uses the same place. Mok uses all places over the base place, the traced character, and a single induction constant per base place raised to $m_i m_j$. This family must have finite multiplicative support, product one and value one on split fibres. The top and bottom local values are inputs. Their global products still have to be compared. These hypotheses do not prove local correspondence, induction of epsilon factors or the classification of the symplectic representations.

`Orthogonal` is the separate analytic input of completed central sign $+1$ on odd-odd pairs. It includes different lengths of an equal cuspidal class. For even-even pairs the square law already suffices. The assumption concerns only the completed GL factors. No adjoint determinant, packet pairing, selection or spectral multiplicity enters it.

## Sources and scope

* Arthur, *The Endoscopic Classification of Representations*, §1.5 pp. 46–47 (1.5.6–7), §4.6 pp. 214–216, Lemma 4.6.1, (4.6.2–4) and Corollary 4.6.2.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §2.2 (2.2.6), §2.4 (2.4.9–14), §2.5 (2.5.3–6), §5.8 pp. 140–143, (5.8.4–10) and Lemma 5.8.1.

The adapted basis, forms, weight multisets and stated analytic hypotheses are inputs derived from the structure of this calculation. The references describe the standard representations and sign calculation. They do not supply the Lean realizations or discharge the analytic inputs here.
