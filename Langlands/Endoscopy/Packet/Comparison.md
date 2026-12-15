# Comparing the occurrence quotients

The three statements in `Langlands.Endoscopy.Packet` concern any finite
index type and `GoodFamily` on it. The index type can be empty. They express
the linear algebra of the presentations in AGIKMS §1.5. The module states
the general results and checks specializations in Lean.

## Identifying repeated summands

Write $k=\mathbf F_2$, $A=k^\iota$, and $C=\iota/{\sim}$. For
$x\in A$ put $p(x)_c=\sum_{i\in c} x_i$. `CollapseStatement` asserts
$A^0\subseteq A^+$, $\ker p=A^0$ and the existence of a linear equivalence
$E:A/A^0\simeq k^C$ with

$$
E([x])=p(x),\qquad
\sum_{c\in C}\dim(c)E([x])_c=\det(x),\qquad
E([z_\psi])_c=\#c\pmod 2.
$$

Here $\dim(c)$ is the dimension of any one summand in the class. The
reason for this formulation is that choosing one representative per class
allows each basis vector to be replaced by its representative modulo a
pair relation. This operation preserves the weight of the basis vector
and counts every occurrence once in the image of $z_\psi$.

## The determinant kernel

Let $R=A^0+kz_\psi$. Both statements specify the map on representatives.

* `SpComparisonStatement` assumes $\det z_\psi=1$. It asks for a linear
  equivalence $A^+/A^0\simeq A/R$ agreeing with `spMap`. The source of the
  inverse is the adjustment $x\mapsto x+\det(x)z_\psi$, which has
  determinant zero and changes the representative only by a multiple of
  $z_\psi$.
* `EvenComparisonStatement` assumes $\det z_\psi=0$. Then $R\subseteq A^+$,
  so $\det$ induces `evenDet` on $A/R$. The statement identifies $A^+/R$
  with its kernel by `evenMap`. It also asks that `evenDet` be surjective
  exactly when some summand has odd dimension, since the images of the
  coordinate vectors generate the image. Thus the formulation includes
  the case where the determinant is identically zero.

These are comparisons of finite quotients. No identification with a
centralizer or assertion about packet existence enters the statements.

## Examples

Both families use a single isomorphism class and dimension $2n+1$ for
arbitrary natural $n$. The Lean examples compute the image of $z_\psi$
without assuming the comparisons. They also apply the two parity statements
as hypotheses, checking the requisite parity in each case.

| Family | Occurrences | Collapse | $\det z_\psi$ | Image of $z_\psi$ |
| --- | --- | --- | --- | --- |
| `Examples.twoOdd n` | `Bool` | $(x,y)\mapsto x+y$ | $0$ | $0$ |
| `Examples.oneOdd n` | `Unit` | $x\mapsto x$ | $1$ | $1$ |

For the pair the class contains both Booleans, so the coordinate is
$1+1=0$ in $k$. The even statement specializes to a surjective determinant
on the full quotient since the first summand already has odd dimension.
For the singleton the sole class has one element. The symplectic statement
specializes to the equivalence induced by inclusion of the determinant kernel.

## Source

AGIKMS §1.5, pp. 20–21, especially the pair relations on p. 20 and the
symplectic and even orthogonal presentations on p. 21. The class coordinates,
kernel comparison and examples are consequences suggested by these
presentations, with the linear algebra explained above.
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3`, folder SHA-256
`f6f6af43b252725eb21cf10016a5b2017d52f439438f66f0df99aebc883c2042`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
