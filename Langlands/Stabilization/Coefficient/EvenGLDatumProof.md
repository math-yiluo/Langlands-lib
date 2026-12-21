# The simple elliptic datum of the pinned twist in even dimension

`evenGLDatum` proves [`EvenGLDatumStatement`](EvenGLDatum.md). For a number
field $F$ take $W=\Gamma_F$ and let $n>0$ be even. Write $J$ for the signed
antidiagonal, $\theta(x)=J\,{}^tx^{-1}J^{-1}$ and
$P=\{x\in GL_n(\mathbb C):xJ\,{}^tx=J\}$. The matrix input is
[`evenGLFixed`](EvenGLFixedProof.md). It gives connectedness of $GL_n(\mathbb C)$
and $P$, identifies $P$ with the fixed points of $\theta$, and computes the
centralizer of $P$ in $GL_n(\mathbb C)$ as the scalars.

## Constructing the datum

The base extension is the full product $GL_n(\mathbb C)\times W$. The identity
`twist_twist` supplies the inverse of the multiplicative equivalence $\theta$.
For inverse transpose, both the underlying matrix and its inverse vary
continuously, by transposing the entries of $x^{-1}$ and $x$ respectively.
Conjugating by $J$ preserves continuity.

In the [doubled realization](../../Endoscopy/Data/Doubling.md), let
$d(x)=\operatorname{diag}(x,\theta(x))$ and let $S$ exchange the two blocks.
The identity $S d(x) S^{-1}=d(\theta(x))$ and injectivity of $d$ show that
$d(x)$ commutes with $S$ precisely for $x\in P$. Use $S$ as the endoscopic
element. It is semisimple since its square is the identity and $X^2-1$ is
squarefree over $\mathbb C$.

`centralizer_datum` takes the subgroup of the ambient extension whose matrix
coordinate commutes with the twist. This is relatively closed as the equalizer
of left and right multiplication into a Hausdorff matrix group. In this case
its fibre at $1$ is $d(P)$, connected as a continuous image. It is therefore
the full identity component required by `EndoscopicDatum.dual_eq`. The section
$w\mapsto(1,w)$ is continuous and multiplicative. Commutation gives the
conjugation law with trivial cocycle, and both cocycle conditions follow from
`SL2EllipticTorus.isCocycle_one` and `SL2EllipticTorus.cohomologous_one`.

## The centres in every pinned realization

For any `SimpleTwist` satisfying `IsPinnedGL`, membership of $(g,w)$ in the
ambient extension means $g=d(x)$ for some $x$. In the endoscopic extension
it means $g=d(x)$ for some $x\in P$, by the `fixed` field. Neither condition
depends on $w$. Thus centralizing the kernel of either projection to $W$
is equivalent, for a matrix lifted over $1$, to centralizing the entire
extension. This proves both fixed-centre equalities.

If $d(x)$ commutes with $\widehat H=d(P)$, injectivity of $d$ implies that
$x$ centralizes $P$ and hence is scalar. Conversely $d(zI)$ centralizes
all of $\widehat G=d(GL_n(\mathbb C))$. Consequently the fixed centres are
\[
 U=\{d(zI):z\in\mathbb C^\times\},\qquad V=U\cap\widehat H.
\]
Since $\theta(zI)=z^{-1}I$ and $n>0$, membership in the intersection is
equivalent to $z^{-1}=z$. This gives $V=\{1,d(-I)\}$. Already $V$ itself lies
in the ambient centre, proving ellipticity. The group $U$ is connected as
the continuous image of $\mathbb C^\times$. Its elements commuting with $S$
are precisely those in $\widehat H$, so `kappaG` equals $V$. Also `overlap`
equals $U\cap V=V$.

## Automorphisms and connected quotients

For an automorphism $d(x)$ the conjugacy condition on $S$ reads
\[
 d(x) S d(x)^{-1} = d(zI) S,
 \qquad\text{equivalently}\qquad x\theta(x)^{-1}=zI.
\]
Choose $t\in\mathbb C^\times$ with $t^2=z$ and put $a=tI$. Then
$x=a(a\theta(x))$ and $\theta(a\theta(x))=a^{-1}x=a\theta(x)$.
Thus `factor_aut` writes every automorphism as a product in $U\widehat H$.
Conversely each element of $U$ centralizes the endoscopic extension and
conjugates $S$ to its own square times $S$, so it is an automorphism acting
trivially on $\widehat H$. The inclusions `dual_le_aut` and `dual_le_outKernel`
handle $\widehat H$ itself. This proves the subgroup join formula and shows
that every automorphism acts by an inner automorphism.

It follows that `centralLifts` is exactly $U$. The factorization shows that
`centralMap` from this connected group onto `AutModDual` is surjective. It is
continuous as the inclusion followed by the quotient map. The quotient map
from `centralLifts` onto `centralQuotient` is also continuous and surjective,
which proves both connectedness assertions of [`SimpleGeometry`](SimpleTwist.md).
