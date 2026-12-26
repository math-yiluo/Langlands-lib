# Recursive discrete distributions on global endoscopic data

Arthur, *A stable trace formula I*, §7, pp. 100–101, (7.11), uses the
shift \(t'=t+\|\operatorname{Im}(d\widetilde\eta'_1)\|\) and sets
\[
 I^{G,\mathcal E}_{t,\mathrm{disc}}(f)=
 \sum_{G'\in\mathcal E'_{\rm ell}(G)}
 \iota(G,G')\,\widehat S^{\widetilde G'}_{t',\mathrm{disc}}(f')
 +\epsilon(G) S^G_{t,\mathrm{disc}}(f).
\]
The quasisplit case determines the last term by subtraction. This module
implements the recursion for a family of actual ordinary discrete systems
with transfer and support hypotheses. It separates the operation of
subtraction from the assertion of stability.

## Inputs and normalization

A `Site` uses a global `Setting`, a `DiscreteSystem` for its K-group, a
level and estimates at all its refinements. `Site.ordinary` is
`AdelicDiscrete.distribution` with the component measures, central character
and quotient probability measures of §3, (3.5)–(3.6), pp. 39–40. Real
radii are used throughout, with \(t\geq 0\) the intended application.

A `Diagram` assigns a `Site` to each index. Its `Link` for every proper
elliptic class has a `RealizedRepresentative`, a `TransferSetup` with the
common source levels and the target site's levels, and `TransferData`.
`Restrictions` identifies the target group, torus and character with the
auxiliary ones. Its `Valid` hypotheses provide the transfer on restricted
tensors from §4, pp. 61–65. The designated auxiliary component is
quasisplit and witnesses the same property of its K-group. Transfer uses
only this summand, with zero in the remaining entries. `Link.shift`
is the nonnegative parameter added to the radius. Identification of this
parameter with the norm of the imaginary differential in Arthur's
coordinates is an additional requirement for specializing the recursion.
The coefficient is `Setting.iota` cast from the rationals to the complex
numbers. Identifying it independently of choices of representatives is a
separate comparison.

For each projected source tuple the diagram assumes that the quotient
transfer vanishes off the classes unramified outside some admissible
finite set with `DenseInertiaOutside`. Using `EllipticFinitenessStatement`
then makes every sum pointwise finite. The proof uses linear representatives
of quotient transfer, which send the zero class to zero. Summability gives
additivity of the sum and multiplication by a scalar commutes with the sum.

## Recursion and evaluation

`Link.decrease` applies the proper-class comparison under `DimensionBounds`.
The well-founded recursion for `residual` uses only strictly smaller
`Geometric.Descent.inductionRank`. A step either decreases the derived
dimension or passes from a non-quasisplit group to a quasisplit one of
the same derived dimension. No form on a smaller group is supplied as
input. `residual_eq` identifies the result with `ordinary` minus `proper`.
`stable` uses this residual on quasisplit groups. The identity
`endoscopic_quasi` is the defining subtraction, and `endoscopic_other`
retains the entire proper sum for a non-quasisplit group.

`LowerNull` is the precise requirement that the recursively calculated
auxiliary forms at the shifted radii annihilate the spans of images of
null target tensors. Under this hypothesis `transferred_match` computes
the summand using any `IsTransferAt` match by quotient descent. Without
that hypothesis the recursion only evaluates chosen linear representatives.
`proper_hasSum` records the proper sum. `endoscopic_hasSum` restores the
principal class under explicit assumptions of its elliptic relevance and
unit coefficient in the quasisplit case.

The module proves neither the comparison of the selected kernels with the
full geometric stable kernels nor stability of the residual. The identity
of the endoscopic expression with the ordinary trace for non-quasisplit
groups also requires a separate argument. No part of Global Theorem 2 is
used to define the forms.
