# Assembling a generic parameter and its Levi

`WeakGlobalization.WeakAssemblyStatement` concerns the standard images in
Arthur (6.3.1)–(6.3.4) and Mok (7.3.1)–(7.3.4). It works at the level of
[formal sums and localization](../Parameter/GlobalGL.md). In the weak
intertwining application the ambient datum is simple and a block is
repeated. There is no composite elliptic membership premise.

## The local problem and the earlier input

`LocalData I W` uses the Weil group at the distinguished finite place,
with the Deligne factor in the source of each `LRep`. The supplied
representatives are bounded on the Weil group and irreducible on the full
source. Their classes, with the ranks attached, are pairwise distinct.
Only the Arthur factor has length one. The invariant forms specify the
ordinary or conjugate parity. A negative sign is encoded by `true`.
In the unitary convention the signs are those of standard images, including
the twists of the chosen embeddings.

For each index $i$ the prescribed multiplicity is $m_i>0$. The rank $n_i$
is positive and strictly less than the total degree $N=\sum_i m_i n_i$.
A block of type opposite to the ambient target occurs evenly. The chosen
Levi gives $m_i=2g_i+r_i$, with $r_i\leq 1$, where $g_i$ counts general
linear factors and $r_i$ counts copies in the classical residual parameter.
`LocalData.signs` gives the corresponding [determinant constraints](WeakPacket.md).
A special orthogonal dual group imposes the dimension relation. The
unitary group imposes none.

`LocalData.Simple` takes the global GL labels in `CuspidalData`, a duality,
a type function, and a localization on classes. Each simple label is
fixed by the duality, has the prescribed type and localizes to its prescribed
class. These are the blockwise inputs from the smaller-degree construction.
One can use the [fixed cuspidal classes](../GlobalPacket/Blocks.md) with
ordinary or conjugate contragredience. The abstract calculation also works
with a larger ambient set of cuspidal classes. It does not deduce existence
of the fields, representations, local correspondence, or type assignment.

## Construction and conclusions

`assemble` replicates each indexed block the indicated number of times.
`param`, `glPart`, and `residual` apply it to the same global length-one
blocks with vectors $m,g,r$. In particular these are defined before any
restricted trace setting is given. The rank, duality, parity, and
localization assertions in `Assembled` can be seen as follows.

* Equality of global blocks implies equality of their distinguished images
  and hence equality of indices. Counting copies therefore recovers the
  prescribed multiplicities. The rank sum gives the degree, and every
  block is generic and fixed by duality.
* Integer division recovers $g_i=\lfloor m_i/2\rfloor$ and $r_i=m_i\bmod 2$.
  A residual block must have the correct sign and occurs just once. Thus the
  residual sum is elliptic in the formal GL sense, which allows the empty
  residual parameter. Induction adds the general linear part together with
  its dual to the residual part. Localization of all three sums is termwise.
* Positivity identifies the support with exactly the listed blocks. An
  arbitrary sum supported on those blocks is recovered by taking its
  occurrence counts, including zero. This is the whole `Generated` family
  before restricting to degree $N$. All its localizations use the same
  multiplicity vector as the corresponding global sum.

The statement treats the standard image. Realization of an endoscopic
embedding, central characters, and local restrictions away from the
distinguished place require the additional arithmetic data. It does not
assert a discrete automorphic occurrence for the assembled parameter.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  pp. 319–322 application of Corollary 6.2.4, (6.3.1)–(6.3.4) and Proposition 6.3.1(i),
  pp. 329–331 (6.3.12) and (6.4.1).
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  pp. 196–198 Corollary 7.2.7, (7.3.1)–(7.3.5) and Proposition 7.3.1(i),
  pp. 200–203 Remark 7.3.2 and (7.4.1)–(7.4.4).
