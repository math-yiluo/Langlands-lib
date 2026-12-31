# Proper labels from matching standard Frobenius matrices

Arthur, *The endoscopic classification of representations*, §3.3,
pp. 138–141, uses the unramified correspondence on families of classes.
`HeckeBlockMatricesStatement` gives a matrix criterion for using that
correspondence in the proper terms of §3.4, pp. 149–151,
(3.4.8)–(3.4.10). See also Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5,
§4.3, pp. 94–96, (4.3.11)–(4.3.21). The GL shifts within each block
are those of the display preceding Arthur (1.4.1), p. 27.

## The transferred orbit

Fix a representative \(a\) at a finite level and a
[Hecke transfer](HeckeTransfer.md) \(T\). At almost every base place
\(v\), `Image` asks that the orbit of a target lift \(x\) match the
orbit of \(a_v\). Thus one element of the endoscopic subgroup over
Frobenius represents the target orbit and gives the source orbit under
the auxiliary embedding. The same \(x\) is used at every \(w\) above
\(v\). The standard matrix at \(w\) is the indicated submatrix of
the inertia-degree power of the lift.

The graph of `T.transfer` supplies matching families for the source
class and its image. The source family agrees with \(a\) outside a
finite set. There the Satake identity on each spherical basis test
gives the same value on the graph's target orbit and the orbit of
\(x\). Separation identifies those orbits. A compatible representative
of the transferred class agrees with the target family almost
everywhere. Assuming the [dual charts](HeckeDualBlocks.md) almost
everywhere, `Chart.invariant` gives the same characteristic polynomial
for every lift of that representative. This proves `represents` from
the polynomials of the chosen lifts.

## Matrix criteria

`Upper X B C` means that after a change of basis and reindexing, \(X\)
is block upper triangular with diagonal blocks \(B,C\). Its characteristic
polynomial is their product for every upper right block.

* `Product` uses a fixed representative of each lower class. At each
  \(w\), `At` permits a standard matrix of any lift of that representative.
  The diagonal blocks are the two such matrices scaled by the respective
  twists. `at_poly` compares the fixed representatives with the ones
  in the two twists. Scaling the roots of their polynomials now gives
  the product of the two `Twist.output` families.
* For `Full`, the diagonal blocks are the given GL matrix \(B(v,w)\)
  and the inverse transpose of \(B(v,w')\), with \(w'\) the place
  specified by `Exchange`. The second characteristic polynomial is
  the normalized reciprocal at \(w'\). `Residual` allows these two
  blocks on a stable subspace and a twisted lower block on the quotient.
  Applying the upper triangular formula twice includes this last
  factor.

With the degree equations, compatible lower moments and the indicated
identities for \(t^2\), these calculations give the [proper label
conditions](HeckeBlockSources.md) `Pair` and `Induction` at the actual
transferred class. In the Levi cases one supplies the
[GL description](HeckeBlockTransfer.md) of the matrix polynomials by
a formal sum of the prescribed degree. A residual label must also have
a nonempty lower discrete selection. Positivity of the GL degree follows
from the ambient positive degree or the strict inequality for the lower
degree. These label conditions only use \(t^2\). Their application to
`Reads` uses nonnegativity of \(t\).

The matching matrices and dual charts are local endoscopic and
normalized induction inputs. Identification of the GL and lower
labels uses the classification programme, and the squared size rules
require the compatible trace formula metrics. This criterion treats
one transfer at a time.
