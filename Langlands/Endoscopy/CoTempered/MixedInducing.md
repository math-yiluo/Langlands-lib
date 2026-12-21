# The smaller inducing A-parameter of case (c)

`MixedInducingStatement` describes the inducing A-parameter of the smaller data in the last inductive step of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), §7.6, pp. 132–137. This is case (c) of Lemma 7.2.3. The file states the result and does not prove it.

## The parameter in the source

Write $d = 2x+1$ and $t = 2y+1$ for the two endpoints of the chain `C` and $m$ for the multiplicity of $\rho_1\boxtimes S_d$ in the tempered parameter $\phi_0$. At the start of §7.6 the source defines
$$\phi_{\sigma_0'} = \phi_0 - \rho_1\boxtimes(S_{2x+1}^{\oplus m-1}\oplus S_{2y+1}) \oplus \rho_1\boxtimes S_{2x-1}^{\oplus m-2},\qquad \widehat\psi_0' = \phi_{\sigma_0'}\oplus\rho_1\boxtimes S_{2x}\boxtimes S_2 .$$
The inducing A-parameter $\psi_0'$ of the smaller representation is obtained from $\widehat\psi_0'$ by exchanging the two copies of $\mathrm{SL}_2$. Its blocks are $\rho_b\boxtimes S_1\boxtimes S_l$ for the blocks $(b,l)$ of $\phi_{\sigma_0'}$, and $\rho_1\boxtimes S_2\boxtimes S_{d-1}$. In the Library the multiset of blocks of $\phi_{\sigma_0'}$ is `MixedGamma.base C`. When $d = 2$ the $m-2$ blocks $\rho_1\boxtimes S_0$ are zero; the filter `0 < z.2` removes them.

## Setting

The data are a packet case `c`, a chain `C` in case (c) (`C.CaseC`), names `I : MixedKeys.Names c` for the tensor blocks in the catalog, an involution `dual` fixing `C.ρ` and the GL class, and a presentation `P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)` of the smaller key. By `P.inducing`, the catalog blocks of the smaller residual key `P.p.residual` are the images under `I.block` of the swapped residual blocks of the replacement. The Weil coordinates of the smaller residual group are those of the original data carried along the rank change and the presentation: `(c.T.field.atRank P.change.same).atRank P.p.same`. These are the coordinates of `JacquetRank.inducingParam`.

## Hypotheses

- `B.Presents P.p.residual`: the class of the smaller residual key is presented by the traces of its catalog blocks.
- `ρ b` is an L-representation of dimension `c.X.dim b` on the common Weil group, trivial on the Deligne `SL₂`.
- Catalog identification. For every class `b` of a block of the original tempered parameter `c.X.φ₀` and all `l, m`, the catalog block `I.block (b, l, m)` at the smaller residual group has the character of the tensor block $\rho_b\boxtimes S_l\boxtimes S_m$. The block is `arthurBlock (ρ b) l m`, read in the coordinates above. The trace is compared at every element `((w, d), a)` of the source group. This is the only property of the names that the statement uses.

No parity of the blocks is assumed, so the statement applies when the GL pair has the same type as the original group and when it has the other type.

## Conclusion

There is an A-representation `ψ₀` of degree `P.p.residual.G.degree` on the common Weil group with three properties:

1. A representative `ψ` of the class of `P.p.residual` has the same trace as `ψ₀` in the coordinates above. This is the form of `JacquetRank.inducingParam` and `MixedMember.Input.inducingParam`.
2. One invertible matrix `g` conjugates `ψ₀` to the block-diagonal sum, under an enumeration `σ` of coordinates, of the blocks `arthurBlock (ρ (b j)) (a j) (e j)`. The triples `(b j, a j, e j)` list $(b,1,l)$ for each block $(b,l)$ of positive length in `MixedGamma.base C`, together with $(\rho_1, 2, d-1)$. This is the presentation hypothesis on `I.ψ` in `MixedModelsStatement`.
3. Some A-representation `A` is simultaneously conjugate (`SimConj`) to the swapped mixed block $\rho_1\boxtimes S_{d-1}\boxtimes S_2$, that is to `arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2`. This is the tensor model used for the hatted side in `MixedModelsStatement`.

## Proof outline

The following argument shows that the statement holds.

- `PacketTable.Presents` supplies a representative of the class of `P.p.residual` whose trace is the sum of the traces of the catalog blocks. Transporting it along the coordinate isomorphism `move` gives `ψ₀`, and (1) holds by construction.
- The multiset identity. The swapped residual blocks of the replacement, read with natural-number lengths, are the triples in (2). This uses `JacquetBlocks.removedA`, `1 < C.m` from `C.CaseC`, `2 ≤ C.d`, and the positivity of the lengths in `c.X.φ₀` (`StarCaseRealization.length_pos`).
- The catalog identification then shows that the character of `ψ₀` is the sum of the characters of the blocks in (2). The degree matches by `P.degree`. Each class `ρ b` is bounded on the Weil group: by the catalog identification at `(b, 1, 1)`, it has the character of a bounded catalog block. Hence each block and their sum are A-representations. The Library proves complete reducibility of A-representations (`completeReducibility`). For semisimple representations, equal characters give an equivalence in characteristic zero (`equiv_of_character_eq` in `Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity`). Writing that equivalence as a matrix gives `g`.
- For (3), take for `A` the A-representation of the block $\rho_1\boxtimes S_{d-1}\boxtimes S_2$. The class `C.ρ` occurs in `c.X.φ₀` by the chain field `mem`.
