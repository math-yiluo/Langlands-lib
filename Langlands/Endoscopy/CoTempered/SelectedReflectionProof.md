# The image of the selected standard and the action of the top reflection

`Langlands.Endoscopy.CoTempered.selectedReflection` proves
[SelectedReflectionStatement](SelectedReflection.md). Write $i$ for `M.into`,
$V$ for the vertical map, and $R$ for the top operator. The image of $Vi$ is
the distinguished copy of $\pi$ given by `X.incl`. At even Arthur length $b$,
$R$ is the identity on the entire top induction. At odd length the result is

$$
R(i(v))=\langle e_\tau,\tau\rangle_{\phi_\tau}\,i(v).
$$

Here the pairing denotes `X.residualValue`, with the neutral component used
for an unmarked block. The odd formula concerns only the selected standard,
even when the top induction has another summand.

The argument follows Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 6.4.3, pp. 112–114, with the tempered scalar step
from Lemma 1.10.2 and Remark 1.10.3, pp. 30–32 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The decomposition into tensor factors, triviality of the GL operator, and
the descriptions of the middle operator for each parity are hypotheses.

## The tempered packet at odd length

The marked residual key `H.τ` is tempered and belongs to the same family
as $G$. Its standard degree is at most that of $G$ by `H.degreeτ` and the
odd-length bound. In `SelectedReflection.tempered_input`, a strict inequality
allows the lower-degree clause of `PacketInput`. At equality, `same_index`
identifies the group indices by cases on the family, retaining the even
orthogonal discriminant or unitary extension. Thus the tempered clause at
$G$ applies. Either way, the same local system gives ECR2 and A-LIR.
`TemperedInput` makes the occurrence map to the support injective, so equal
labels force equal occurrences. This proves multiplicity freeness.

Second countability gives regularity of Haar measure. After identifying
the residual member by `H.residual`, `in_coordinates` uses `Middle` to
obtain a presentation, a reflection word $z$, an inducing occurrence and
an equivalence $E$ taking the middle operator to the corresponding
`selfMap`. The compatibility clause of A-LIR supplies counts and a splitting
of the inductions. [The trace comparison](../Classification/TraceScalarProof.md)
`traceScalar` gives `Acts` for these counts.

## Why the formula holds on the specified copy

The map $E\iota$ with $\iota=$ `T.ι` need not be an inclusion chosen by the
splitting. For any intertwining map $f$ from the selected member into this
induction, `any_copy` uses the projections $p_j$ and inclusions $i_j$ of
the splitting to write

$$
f(v)=\sum_j i_j p_j f(v).
$$

If the label of $j$ differs from the selected label, the models are
inequivalent admissible irreducibles, so `admissibleSchur` gives $p_j f=0$.
If the labels agree, `N.preserves` and multiplicity freeness identify the
occurrence assigned to this summand with the selected occurrence. Applying
`Acts` to $i_j$ gives the selected sign on this term. By linearity,
`across_sum` gives the same sign on $f(v)$.

`reflection_sign` computes this sign using `componentHom_word` and the
[single-reflection formulas](../Classification/NormalizerGroup.md). For a
block of good type, `Marks` identifies a block equal to the inserted one.
`Packet.GoodFamily.gen_eq` identifies their generators in the component
quotient even if the positions differ. For the other type, the component is
zero in additive notation and `Marks` gives `none`. In both cases the sign
is the specified residual pairing. Taking $f=E\iota$ and cancelling the
linear equivalence $E$ yields the scalar formula on `T.ι`.

## Image and top action

From the Jacquet, reordering and matching-factor hypotheses,
[`selectedApplication`](SelectedApplicationProof.md) gives the largest
proper submodule condition, nonvanishing of reordering on the selected copy,
multiplicities one and zero on the standard and its complement respectively,
and transfer of the multiplicity between the two fine inductions. Together
with `M.vertical = C.vertical` and the staged actions, these are the inputs to
[`selectedStandard`](SelectedStandardProof.md). Its conclusion
`M.Specialization` gives the image and the action on $i(v)$.

For the stronger even-length conclusion, apply `T.viewTop` to an arbitrary
top section. At every argument both tensor factors act by the identity, so
`TensorProduct.map_id` leaves the value unchanged. Injectivity of `T.view`
then gives $R=1$ on all sections.
