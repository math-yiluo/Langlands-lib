# Absolute and finite transfer factors

Arthur, *A stable trace formula I*, §4, pp. 59–62, equations (4.1)–(4.4)
and Lemma 4.3 motivate this scalar calculation. We retain the matching
locus and the local factors from `TransferSetup` and `TransferData`.
A `Pair v` consists of a regular auxiliary index and a source index
satisfying the image condition. Thus `TransferData.value` is the actual
nonzero matrix entry, viewed as a complex unit. Entries off the image
locus are still zero in the matching matrix. An `AdelicPair` requires
both indices to come from the indicated adelic points, including a fixed
global component on the source side. A `BasePoint` additionally has
rational auxiliary point.

`ProductFormula` supplies the relative factors, their cocycle law,
finite multiplicative support relative to a base point, and scalar values
of the global pairing. The base point comparison is an input
\[
  \prod_v \Delta_v(c_v,b_v) = p(b)/p(c).
\]
It also supplies the canonical factors away from the ramified set, with
the hyperspecial condition on the source, local comparison and support.
The construction of the Tate–Nakayama pairing and the verification of
these inputs for Langlands–Shelstad factors are outside this calculation.
In `independent` the cocycle law and the comparison imply that
\[
  \Delta(x)=\prod_v\Delta_v(x_v,b_v)\,p(b)^{-1}
\]
is independent of the base point.

`Normalization P b` requires the local comparison with the values at
$b$, the canonical values there off the ramified set, and (4.3) for the
product of the remaining values at $b$. The local comparisons propagate
the canonical normalization to every matching pair at a good place.
Since the ramified set lies in the finite exceptional set, the resulting
adelic family has finite multiplicative support. Splitting the product at
the ramified set gives $p(b)^{-1}$ at $b$. Multiplying the local comparisons
now proves `Normalization.global` on any adelic pair. Splitting again at
an admissible finite set $V$ gives `factorAt_eq`,
\[
  \prod_{v\in V}D_v(x_v)=\Delta(x)
    \left(\prod_{v\notin V}\Delta^{\rm can}_v(x_v)\right)^{-1}.
\]
All products over infinite sets use `finprod`, with support controlled
before splitting or distributing. The finite product `factorAt` also
makes sense for local choices without an adelic realization.
