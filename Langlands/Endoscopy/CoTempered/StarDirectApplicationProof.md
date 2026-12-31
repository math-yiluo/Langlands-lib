# From the matched row to the scalar action

`starDirectApplication` proves [StarDirectApplicationStatement](StarDirectApplication.md).
The three conclusions concern the original local system $L$. At every key in
range the proof gives marked scalar tests and the distinguished action. At
the key of each co-tempered parameter of $G$ it gives the full scalar action.

This is a conditional application of the reduction in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, Corollary 6.5.2 and the opening of §7,
pp. 118–119 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
It concerns the summand relation in Theorem 1.10.5(2), p. 33. The
matching, component and direct induction implications, the spectral
comparison, the chart data and analysis, the models and the marked
diagrams remain hypotheses. In particular, `StarDirectModels` includes
(⋆) in the almost supercuspidal case on the matched row.

## The system restricted to the ambient degree

Write $R=\texttt{StarBounded.cut}\,(\deg G)\,L$. Ordered normalization
uses the orbital and transfer matching hypotheses and the trivial endpoint
to turn the supplied charts into `OrderedSwap.Data`, including the
one-block comparisons. The packet and component tempered inputs restrict
to $R$. For the tempered pairings, injectivity follows by subtype
extensionality. For surjectivity, attach the degree bound to a preimage
in the original packet.

Transport assignment, the star relation and the virtual relation to the
restricted Aubert family. Ordered transfer now supplies the ambient
character identity, the comparison for the swapped presentations and the
residual character data. The assembly implication uses chart analysis
and the equal-exponent and co-tempered row identities from
[`UntwistedGL.identity`](../UntwistedGL/IdentityProof.md). It gives chart
factorizations, normalization with residual scalars, and swapped geometry
with a reflection comparison at one block. The component row gives
multiplicity freeness and, using the swapped geometry at every
presentation, compatibility.

These facts form `StarComponentInputs` on $R$. Apply both the model and
diagram hypotheses to these same inputs. The [direct steps implication](StarDirectSteps.md)
uses the row and power lemmas, the original tempered input and pairings,
the spectral comparison, the row models and the label bijection to turn
the resulting direct models into `StarPacketSteps` on $R$.

## One block and the return to the original system

Fix an in-range key $x$, a one-block presentation $p$ and realized counts
$N$. The private lemma `residual_lt` uses the balance identity
$$
\deg(x.G)=\deg(p.\mathrm{residual}.G)+2\sum_j\dim(p.\mathrm{gl}_j).
$$
The list of dimensions is nonempty since $p.t=1$, and each dimension is
a product of two positive integers. Thus the residual degree is strictly
less than $\deg G$. Swapped geometry gives residual co-temperedness, so
the component row applies at the residual key and gives multiplicity
freeness there.

With that fact, normalization, the packet steps and the marked diagram for
$N$, the [field tests](StarFieldTests.md) give `HasStarTests` and an
implication from multiplicity freeness at $x$. Apply the row again at $x$
to obtain `Distinguished` for every splitting of $N$. For each residual
occurrence this gives a summand on which the flip acts by the prescribed
scalar. `StarUncutStatement` transports the marked tests to $L$ and the
second part of `StarBoundedDistinguishedStatement` transports the actions.

For the full action, fix a co-tempered $\psi$ of $G$. Its key is in range
by equality of the groups. On $R$, the component row combines the marked
tests with a swapped presentation and its own reflection comparison to
produce `DiagramStages` for each one-block splitting. With compatibility,
multiplicity freeness, normalization and residual scalars, these stages
let [`packetCharts`](PacketChartsProof.md) build a tower for every
prescribed splitting at the key of $\psi$. The component scalar reduction
gives `Scalar` there. The scalar equivalence at the degree bound carries
this result back to $L$. Thus each presentation admits realized counts
for which the action holds for every word and every copy of each summand.
The distributional identity of Corollary 1.10.7 is outside this conclusion.
