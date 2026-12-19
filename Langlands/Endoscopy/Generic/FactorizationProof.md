# Construction of the endoscopic extension

`Langlands.Endoscopy.Generic.factorization` proves
[`FactorizationStatement`](Factorization.md). Given a tempered parameter
$P$ with matrix coordinate $\varphi$ and dual group $D$, and $x$ in the
centralizer of the parameter whose matrix is semisimple, it constructs a
`TemperedParameter.Factorization` at $x$ whose embedding has image
$H\,\varphi(L_F)$, where $H=Z_D(x)^\circ$ and $L_F$ is
`Parameter.LSource`. The semisimplicity hypothesis only fills the
`semisimple` field of the factorization; the construction does not use it.

## The connected centralizer as a subgroup

Take the subgroup $H$ of the ambient matrix group obtained from the
identity component of $Z_D(x)=D\cap Z(x)$ (`Subgroup.connectedComponentOfOne`
mapped by the subtype inclusion). By `connectedComponentIn_eq_image` its
underlying set is `P.endoscopicDual x`.

Conjugation by a parameter value is continuous, fixes one and maps
$Z_D(x)$ into itself. Indeed, conjugation by $(\varphi(a),\operatorname{pr}_W(a))$
preserves the kernel $D$ of the L-group over Weil, and $\varphi(a)$
commutes with $x$ because $x$ centralizes the image of $\varphi$. The
image of $H$ is therefore a connected subset of $Z_D(x)$ containing one,
hence contained in $H$.

## The Deligne factor lies in $H$

Use generation of $\mathrm{SL}_2$ by transvections
(`Matrix.SL2.transvection_induction`). On each transvection subgroup the
matrix entries of the parameter are continuous in the transvection
coordinate, since the condition `AlgebraicL` in the definition of `LRep`
writes each entry on the Deligne factor as a polynomial in the entries of
$\mathrm{SL}_2$. The same holds for the inverse, by negating the transvection
coordinate. Thus the image of each such subgroup is connected, contains
the identity, lies over the identity of Weil and commutes with $x$, so it
lies in $H$. Closure under products gives the claim for every element of
the Deligne factor.

## The extension group

Form the subset of pairs

$$
(y\,\varphi(a),\ \operatorname{pr}_W(a)), \qquad y\in H,\quad a\in L_F,
$$

of $\mathrm{GL}_n(\mathbb C)\times W$. Since $\varphi(a)$ normalizes $H$,
it is closed under multiplication and inverses. It lies in the L-group of
$P$, being a product of $(y,1)$ with $(\varphi(a),\operatorname{pr}_W(a))$.

Its fiber over the identity of Weil is $H$: if $\operatorname{pr}_W(a)=1$
then $a$ is the image of an element of the Deligne factor (at an
archimedean place the source is the Weil group itself and $a=1$), so
$y\,\varphi(a)\in H$; conversely $y\in H$ is the pair with $a=1$. As $H$
is connected, the extension group is a `MatrixLGroup`. The lower
parameter keeps the same matrix coordinate $\varphi$ and the same
temperedness proof; it lies over Weil in the extension group by taking
$y=1$.

## The factorization

Subgroup inclusion gives the embedding $\xi$ into the L-group of $P$. It
is injective, continuous and preserves the Weil coordinate, and
$\xi$ composed with the lower parameter is the parameter of $P$ by
definition. The fiber calculation gives the `image` field: the dual group
of the extension is mapped onto `P.endoscopicDual x`. The description by
pairs gives the asserted range of $\xi$: an element of the extension
group is $(y,1)\cdot(\varphi(a),\operatorname{pr}_W(a))$, which is
`P.L.includeDual y * P.parameter a`.

The statement is the dual-side construction used in the proof of Theorem
D.1.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
pp. 180 and 183; the Lean proof follows the argument above.
