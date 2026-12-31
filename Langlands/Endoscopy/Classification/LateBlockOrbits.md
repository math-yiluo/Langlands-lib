# Ordered block partitions and the ordinary elliptic count

`LateBlockOrbitsStatement` gives a sufficient condition for constructing
`Late.StableLifts` on specified lift labels. It specializes the counting
argument of Arthur, *The Endoscopic Classification of Representations*,
§4.4, pp. 192–196, (4.4.4)–(4.4.7), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6,
pp. 125–127, (5.6.13)–(5.6.23), to distinct global blocks. It includes
the original datum at zero as required by `LateStableEvaluation`.

## Sign coordinates

A `blockCuts` vector $t$ records the minus summands by ones. For a
symplectic or even orthogonal group it has determinant zero in additive
notation. For an odd special orthogonal or unitary group every vector is
allowed. `barCut` gives its class in $X=$ `Late.components`. `SameCut`
allows simultaneous reversal of every sign. Both vectors in the
classification must be allowed, so reversal cannot identify two different
allowed vectors when the total dimension is odd in the orthogonal dual.

In the orthogonal duals `side t` is the linear functional on $X$ given by
$u\mapsto\sum_i t_i u_i\dim(i)$ modulo two. The determinant condition on
$t$ makes this independent of a simultaneous reversal of $u$. In the
other cases `side t` vanishes. `cutOrder t` is the order of the kernel
modulo the span of the barred cut inside that kernel. This imposes the
separate determinant conditions and removes the additional central sign.

## Input and conclusion

`BlockLifts` specifies a finite set containing the active Hecke data,
a distinguished original datum, the finite outer groups acting on the
lift sets, and a copy and ordered cut for each lift. The copy index is
`Fin (orbitCount s k)` and keeps the even orthogonal multiplicity.
`Classified` asks for the following facts.

* Every copy and allowed cut occurs up to simultaneous reversal. A copy
  and cut up to reversal determine the datum. Within a datum, having the
  same copy and cut up to reversal characterizes outer conjugacy.
* Exactly the lifts of the original datum have constant signs.
* Each stabilizer has as many elements as the image of `side t`.
* The coefficient is the reciprocal of the product of the outer order
  and the relative center order, taken to be one at the original datum
  and two otherwise. The original coefficient is one.

The conclusion supplies `BlockLifts.Count`, including the bijection of
outer orbits with copies times $X$ and projections onto the stabilizers
with kernel order `center j * cutOrder t`. `BlockLifts.stable` uses this
count on the given lifts and retains their actual ordered vectors. Data
with empty lift sets are allowed. The geometric classification, Hecke
coefficients and identification of lower formulas at these labels remain
separate inputs. This result makes no assertion of spectral exhaustion.
