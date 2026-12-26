# Transport with the localized automorphic character

Arthur, *A stable trace formula I*, §4, pp. 58–60, uses a target
central character and test functions with inverse central action.
The comparison in §6, pp. 82–83, involves a pullback multiplied by a
character coming from a central cocycle. We specialize
[AuxiliaryTransport](AuxiliaryTransport.md) to the convention of
[AuxiliaryTwist](AuxiliaryTwist.md). Write \(p:C\to A\) for the
comparison, from finer to coarser, and \(\chi\) for the direct
parameter character on \(C(\mathbb A_F)\). In this notation the
multiplier on tests is \(\chi^{-1}\).

## Localization

`Attached.Side` specifies the central data and target levels on one side.
The stored extension must be canonical for the indicated projections.
The two sides use a common projection on the original group, the same
original character and the same source levels. `Side.setup` uses the
designated target component and keeps the source as in `TransferSetup`.
The comparison includes a `CentralMap` of the two inverse images of
the central torus, and a `Cocenter` presentation of the ratio.

`insertComponent` takes a point of the chosen local component back
through its localization isomorphism and inserts it at \(v\), with the
identity elsewhere. `insertCentral` does this for the torus.
`insert_map` proves naturality by evaluating at every place.
`insert_embed` uses the local embedding identity in `centralHeight`.
`insert_central_map` uses base change on points and naturality for
change of coefficient ring. Thus `atLocal` restricts the global
character to the chosen model and `local_target` gives
\[
 \alpha_v(z)=\chi_v(i_C(z))\beta_v(k_v(z)).
\]
Here \(\alpha,\beta\) are the two target characters, \(i_C\) is the
central embedding on the finer side, and \(k_v\) is the localized
central map `localK`. `local_embed` proves
\(p_v i_C=i_A k_v\) by base change of the geometric square.

## Test spaces and transfer

`weight` is \(\chi_v^{-1}\). At a finite place `finiteValue` is
\(\chi_v(y)^{-1}g(p_v(y))\). At infinity `jointValue` is
\[
  \left(\prod_{v\mid\infty}\chi_v(y_v)^{-1}\right)
  g\big((p_v(y_v))_{v\mid\infty}\big).
\]
The archimedean function can be a general test on the product.
`local_multiplier` combines the inverse of the local character
identity with multiplicativity. `finite_central` uses this and the
central action on the original test. `joint_central` multiplies the
same identity over infinity and applies the original joint action.

`Analytic` specifies the remaining hypotheses on those exact functions.
They must be smooth in the respective test spaces, compactly supported
modulo the center, and at infinity two-sided finite under the compact
level. Outside a finite set the level maps into the other level, the
weight is trivial there, and membership in the central saturation of
the coarser level pulls back into the central saturation of the finer
one. Under these assumptions `finiteOp` and `jointOp` combine the
proved central laws with the analytic conditions, and pointwise
linearity gives `weighted` on the actual test blocks. `units` uses
the unit characterization to obtain agreement off finitely many
blocks. `weight_trivial` gives weight one at every place for the
trivial presentation, applicable to the first fibre-product arrow.

The transfer conclusions use `TransferData.Hypotheses` on both sides
and `TransferData.AuxiliaryComparison` for this specific `weighted`.
The comparison requires equal ordinary data and the corresponding
identities for the normalized factors and the finite and joint stable
orbital integrals. The strongly regular comparison is supplied by
`Auxiliary.stronglyRegularStatement`. With these inputs, `atPlaces`
keeps the source test fixed when the set contains the new exceptional
set and the old transfer holds there. `adelic` reindexes the source
and applies the induced restricted tensor map on the target.
`transpose` gives the equality on stable distributions by
precomposition. These specialize the descent and tensor arguments
in `AuxiliaryTransport`. The analytic conditions and local orbital
identities are hypotheses throughout.
