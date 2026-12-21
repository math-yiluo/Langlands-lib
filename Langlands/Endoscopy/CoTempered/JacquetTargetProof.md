# Realizing the residual Jacquet packet

`jacquetTarget` proves [`JacquetTargetStatement`](JacquetTarget.md). The construction isolates a step common to cases (a) and (b) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5, pp. 129–132. The new inducing member $\pi'_0$ belongs to the packet for $\widehat{\phi'_0}$. The smaller induction uses the same distinguished GL block and the same tempered part $\tau$ for the selected summand.

The theorem takes the tempered occurrence `Z.occ`, its assigned Aubert row, and a [selection](JacquetRank.md) `M` over `Z.inducing` as inputs. It assumes `StandardRange`, membership of `M.mark` in the allowed range, good blocks `G` with the indicated Weil classes, `JacquetBlocks.Retains`, and `StarGoodBlocksStatement`. The derivative calculation giving the occurrence and the case-specific comparisons with the old character are separate steps.

## Keeping the Weil labels

Transport the original embedding along `M.factors` to obtain `names`. The rank change preserves the distinguished GL representation. Equality induction gives its singleton constituent multiset in the transported coordinates (`transportGL`) and preserves the dimension of every named class (`transportDim`).

For an old block, `dimOnBlocks` recovers its index in the original multiset and identifies its assigned dimension with the rank of its Weil class. Here `baseDim` computes the rank of the base of a tensor block from the dimension of the function space on `Fin m`. For each new index $j$, `Z.param` exhibits its label and length in the derivative parameter. `Retains` supplies an old block with the same label, possibly at a different length. The assumed alignment identifies the transported class with `(G.block j).base`. Thus the old dimension function gives the catalog dimension at $j$. Multiplying by the new Arthur lengths and summing over **indices** counts repeated blocks with their multiplicities. The bad part vanishes by `G.good`, so `B.degree` and `M.U.degree₀` give the required total degree.

## Pulling back the character

The original label set need only embed into the Weil classes. Apply `StarGoodBlocksStatement` with the identity equivalence on the full type of irreducible Weil classes to obtain a function $f$ of class and length. Set the new value at $(z,n)$ to $f(\mathrm{names}(z),n)$. At every index $j$, alignment and the label equality from that realization identify this value with the inducing packet sign `B.sign q.residual M.U.inducingOcc (e j)` by `rc.values`. This realizes all occurrences, including coincident pairs. The statement imposes no character comparison off the support.

The distinguished line satisfies the good-type parity test by `G.parity` and the transported singleton identity. For two new lengths with a common label, `Retains` gives old lengths of the corresponding parities. The original `lengthParity` equates those parities.

## Recovering the occurrence

Combine this realization and parity law with the selected summand and marking to form `b`. Its labels agree by construction with `Z.label`, so `Z.swap` supplies the [swap](JacquetSwap.md). By `M.mark.inducing` the inducing occurrence is the image of the specified tempered occurrence. `Z.swap_occ` applies the inverse assignment and recovers that individual occurrence even when packet labels repeat. Consequently `JacquetSwap.values` applies with `b.lengthParity` to express the realized character on the support as the overlap correction times the tempered generator value.

The chosen key, presentation, data, marking, parameter, dimension function and distinguished label agree by construction. `M.factors` preserves the GL length, and `M.residual` and `M.generator` identify the tempered member and its generator. Finally `M.place` identifies the GL position, so `JacquetRank.good` gives the equivalence of good type at the two ranks.
