# The paired operator in the one-block diagram

`Langlands.Endoscopy.CoTempered.starBlockModel` proves
[`StarBlockModelStatement`](StarBlockModel.md). It constructs a
[paired extension model](PairedExtension.md) and identifies the paired
map of the marked diagram with the self-map in **any** model satisfying
`IsBlockModel`.

The comparison concerns the operator on \(I_P(\pi_M)\) in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§6.3 and 6.5 (`agikms-2410-13504-v3`,
`2410.13504.tex`, lines 7713–7746 and 8360–8390, SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`).
The self-map applies the paired Levi extension to the values of the
normalized intertwiner. The factor \(c^{-1}\) in the main diagram is
separate. The proof identifies the operator before this rescaling and
makes no assertion about its eigenvalue on a summand.

## Construction

Projecting `T.ambient` to the group identifies `X.ambient.group` with
`B.group x`. Substitute this equality and the assumed equality of the
GL group with the selected block group. The heterogeneous equality of
GL labels now gives an ordinary equality. After substituting it,
`PairedExtension.levi` and `R.blockRep` use the same two factors.

For every class in the residual support, `IsBlockModel.tensor` applies
[`admissibleExternalTensor`](../../Representation/Smooth/Factorization/TwoFactorExternalTensorProof.md)
to the chosen representatives of the GL and residual classes. The two
class predicates give admissibility and the choice of representatives
gives irreducibility. Hence the binary tensor satisfies both conditions
required by `Model`.

`IsBlockModel.build` uses the supplied second countability of the two
factors. It takes the parabolic and lift in [one-block coordinates](OneBlock.md)
and `blockOp` for `p.flipAll` at every residual class. All six fields of
`IsBlockModel` then follow by reflexivity.

## Comparison at the inducing occurrence

For a model \(A\) satisfying `IsBlockModel`, `IsBlockModel.same` first
substitutes the group and label equalities, then the parabolic and lift
equalities in that order. The proofs of smoothness in the two inductions
agree by proof irrelevance. The operator equality at a class \(d\) now
identifies the full self-maps by taking `selfMap` on both sides.

Apply this comparison at the support class of `y.1`. Composing its two
identifications in reverse with `StarAt.induction` and `StarAt.paired`
gives an equality of inductions and a heterogeneous equality of paired
maps. By [`StarAt.inducing`](StarSummand.md), this is the class \(d\)
of `T.inducingOcc`. After transport along the equality of inductions,
the maps have the same type and are equal. Thus `IsBlockModel.chart`
can take the identity equivalence in the common representation, giving
an equivalence \(j\) in the original coordinates with
\[
 j(M.\mathrm{paired}(f))=A.\mathrm{paired}(d)(j(f))
\]
for every section \(f\).
