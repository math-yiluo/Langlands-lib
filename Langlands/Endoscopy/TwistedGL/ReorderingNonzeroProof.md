# Nonvanishing of the reordering operator and its composites

`Langlands.Endoscopy.TwistedGL.reorderingNonzero` proves
`ReorderingNonzeroStatement` from `ReorderingValue`. For irreducible admissible
tempered blocks over a p-adic field, let \(r\) list the blocks in weakly
decreasing order of \(\operatorname{Re}(s_{r(i)})\). The normalized operator
\(A\) from this list to the original one exists, is unique and is nonzero.
For every normalized value \(R\) on the original list, \(R\circ A\ne 0\).
Both operators use the same additive character and self-dual Haar measure.

## Proof

The auxiliary lemma `sortedValue_nonzero` starts with an ordered list
\((B,\rho,t)\). It allows the target after applying \(r\) to be identified
with any equal data \((D,\pi,s)\) by `inducedCast`. Substituting the shape
equality makes the heterogeneous equalities of the blocks and parameters
ordinary equalities. Substituting these makes the cast the identity, so the
second operator acts on the permuted data themselves.

Let \(\sigma\) be any permutation. Every inversion \((i,j)\) has \(i<j\), hence
\[
  \operatorname{Re}(t_i-t_j)=\operatorname{Re} t_i-\operatorname{Re} t_j\ge 0.
\]
Thus `temperedHolomorphy` gives holomorphy and nonvanishing for \(\sigma\),
including when real parts coincide. `IsNormalizedHolomorphicAt.exists_value`
gives a value \(U\) for \(r\). Given a value \(R\) for \(w\) on the permuted
list, the same argument on the ordered source gives a value \(V\) for \(wr\).
By `normalizedValue_comp` applied to `normalizedCocycle`,
\[
  R\circ U=V\ne 0.
\]
This uses no length additivity for the product \(wr\).

Apply the lemma to \((B,\rho,t)=(r^{-1}D,r^{-1}\pi,r^{-1}s)\). At position
\(i\) this gives the block and parameter at \(r(i)\), so the block hypotheses
and the ordering hold. `permutedShape_undoSort`, `permutedBlocks_undoSort_heq`
and `permutedParameter_undoSort` give precisely the identification used by
`reorderingMap`. Every `IsReorderingValue` arises by transporting a value for
\(r\) on this source. By `IsNormalizedValue.unique` that value equals \(U\),
so every such map equals the transport of \(U\) and inherits both nonvanishing
conclusions.

## Relation to the quotient diagram

In Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §3.3,
pp. 68–69, Lemma 3.3.1, \(w_2\) plays the role of \(r\) and \(w_1\) that of
\(w\). The paper proves nonvanishing by multiplicity one. Here the cocycle
proves it before restricting the codomain of the second operator to its
image. If \(R=j\circ q\) with \(j\) the image inclusion, then \(q\circ A=0\)
would imply \(R\circ A=0\). Identifying the image and proving surjectivity
onto the Langlands quotient are separate steps.

The source is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
