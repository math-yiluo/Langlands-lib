# Identifying the selected summand of the one-block induction

`Langlands.Endoscopy.CoTempered.StarSummandStatement` relates [the scalar equation](StarEquation.md) and its [packet labels](StarRealization.md) to the [one-summand test](LocalHalving.md). This is an internal comparison for the argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§6.3–6.5, in particular Lemma 6.3.2 and Corollary 6.5.2. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Model and labels

Fix a table of packets $B$, transfers and operators $R$, a presentation $p$ of $x$ and induction data $N$. For an occurrence $y=(d,b)$ of the induction write $c$ for the residual class of $d$. Let $T$ realize the labels of `StarData` $X$ on $p$. In particular $p$ has just one GL index $j$.

`StarAt` requires that the inducing occurrence of $T$ be $d$ and the ambient one be $N.\mathrm{matchOcc}(y)$. It requires smoothness of the binary inducing representation and identifies the diagram induction and paired endomorphism with the induction and self-map in [one-block coordinates](OneBlock.md) for $c$ and `p.flipAll`. The equalities are heterogeneous because the ambient local group occurs inside the marked member of $X$. The equality of that member with `StarMember.ofKey` identifies the groups and the ambient representation models. The normalized map and its extension occur together in `selfMap`. The embedding in $X$ need not equal the one in a chosen packet splitting.

## Statements

* The ambient scalar of $X$ equals the value of the pairing at the marked occurrence on `p.component p.flipAll`. In the good-type case the only term in the sum is the first inserted copy. In the other case the sum is empty and the component is zero.
* Suppose the ambient packet has no repeated irreducible class and $S$ is a splitting for $N$. At any occurrence satisfying `StarAt`, the action `M.Acts` on the marked inclusion implies `R.OnSummand` for `p.flipAll` on the corresponding inclusion of $S$. Multiplicity one is what allows the two embeddings to be chosen independently.
* `StarTest` requires `M.Specialization`, the equation (⋆) for $X$, and a regular value $c_0$ of the quotient at zero with $M.\mathrm{paired}\,M.\mathrm{vertical}=c_0 M.\mathrm{vertical}\,M.\mathrm{top}$. `HasStarTests` requires one such diagram matched by `StarAt` for each inducing occurrence. Under the same splitting and multiplicity hypothesis these tests imply `R.Distinguished`, the reflection action on one summand for each inducing occurrence.

The existence of the marked models, the specialized diagram and the proof of (⋆) are inputs to this comparison. The other summands and the passage to general parabolics require further arguments.
