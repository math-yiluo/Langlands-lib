# The ambient degree in the mixed step

`starPacketC` proves [StarPacketCStatement](StarPacketC.md). Given the
case (4c) chain, the original packet hypothesis, the lift `StarLiftC` and
the comparisons in `StarCaseCLemmas`, it proves that the new ambient
standard degree is strictly smaller and supplies `StarPacketMixed`.

## Why the packet hypothesis applies

Let $d=2x+1$ and $t=2y+1$ be the endpoint lengths of the chain, and let
$m$ be the multiplicity of $(\rho,d)$. Case (4c) gives $m>1$, so for
$k=m-2$ the multiplicity is $k+2$ even with natural number subtraction.
The chain supplies both endpoint occurrences and their parity agreement.
The block realization gives positive lengths and $\dim\rho>0$, and the
lift supplies self-duality. The proof uses only the degree conclusions of
[MixedReplacementStatement](MixedReplacement.md) here, so it takes the
auxiliary type predicate to be constantly true.

For the replacement `MixedShift.replacement` the residual degrees satisfy

$$
  N'_0 + 2\left(k+1+\frac{t-d}{2}\right)\dim\rho = N_0.
$$

The added term is strictly positive, including when $t=d$. The lift
identifies $N'_0$ with the new residual degree. `c.T.degree₀` and
`c.X.degree` identify $N_0$ with the original residual degree. Each
presentation has a single GL block, so `singleDegree` reduces the sum
in each degree balance to the dimension of its marked block. The lift
identifies the two GL blocks. Adding twice their common dimension to
both residual degrees proves $N'<N$ for the ambient groups.

## From the smaller group to the marked summand

For every key of degree at most $N'$, `mixedFactsOfLT` uses the second
clause of `PacketInput` at $N$. This clause covers all parameters at
strictly smaller degree. It supplies the pairing, (ECR2) and the
distributional relation (A-LIR). `LocalIndependenceStatement` supplies
character independence. `StarMixedModels.action` combines these facts
with the models and the marked realization to give the inputs of the
mixed action comparison. The same clause of `PacketInput` supplies both
the tempered case at the new group and all parameters below it.

The proof rewrites the binary induction model using the marked inducing
occurrence. The model, the two occurrence identifications and the paired
operator identification give `StarAt` on the chosen column.
`mixedDiagram` identifies the key's extension with the table field and
uses the topology and analytic data from `StarPathsAt`. Applying
`StarDiagramStatement` with the new packet hypothesis gives specialization
and commutation for this very column.

Finally [MixedCaseStatement](MixedCase.md) takes these diagram facts,
the action data, the parameter expansion and the remaining comparisons,
including `A.same` when the GL block has the same type. The resulting
`StarPacketMixed` records the marked occurrence, the action on its
splitting, the strict decrease of the inducing degree, the specialized
commuting diagram and the implication from the smaller scalar equation
to the original one. The passage from (A-LIR) to action on summands uses
the mixed comparison hypotheses.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See Hypothesis 1.10.4 on p. 32, Lemma 7.2.3(4c) on p. 125 and §7.6 on
pp. 132–137. The degree calculation makes explicit the strict inequality
for the group $G'$ just before Lemma 7.6.2 on p. 135.
