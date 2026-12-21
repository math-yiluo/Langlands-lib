# Reading multiplicity signs on packet occurrences

`packetSigns` proves [PacketSignsStatement](PacketSignsStatement.md). Given the
matching `C` between packet classes and active sign coordinates, it constructs a
linear injection `mark` from `Q.S` to `F.Full`. For a raw sign vector $a$, the
image of `Q.project a` is represented by **any** occurrence vector whose sum
in each class $c$ equals $a_{\mathrm{tag}(c)}$.

## From occurrences to classes

Write $k=\mathbf F_2$, let $T$ be the class sum map `F.collapse`, and let
$z$ be the all-ones occurrence vector. By [Packet.collapse](../Packet/CollapseProof.md),
$T$ induces an equivalence from the quotient by the equal-class relations
$A^0$ to the space of class vectors. In `collapseOnto` we apply the inverse
equivalence and choose a quotient representative. This gives a lift of
every class vector, including the prescribed class sums for $a$.

Let $\pi$ denote projection to `F.Full`, the quotient by $A^0+kz$.
Since $\ker T=A^0\subseteq\ker\pi$, `quotientByParity` factors $\pi$
through a linear map $q$ satisfying $q(Tx)=\pi(x)$. Its kernel is the span
of $m=Tz$, the vector of class multiplicities modulo two. Indeed, if
$\pi(x)=0$, write $x=y+bz$ with $y\in A^0$ to get $Tx=bm$. Conversely,
if $Tx=bm$, then $x-bz\in\ker T=A^0$, so $\pi(x)=0$.

## Descent from raw signs

Let $r$ restrict a raw sign vector to the coordinates given by `C.tag`.
By `C.mult`, the scalar sign vector `B.z` restricts to $m$. Both $a$ and
`B.z` vanish off the image of `C.tag` by `C.active` and the definition of
`B.raw`. Thus `scalar_iff` gives, for each $b\in k$,

$$
r(a)=bm \quad\Longleftrightarrow\quad
 a_j=b\,\texttt{B.z}(j)\quad\text{for every }j.
$$

By `Q.zero` this gives $\ker(q\circ r)=\ker(\texttt{Q.project})$ on raw
signs, even when `B.z` itself violates the determinant condition. Since
`Q.project` is surjective, $q\circ r$ descends to `mark`. Two elements with
equal images have lifts whose difference lies in this common kernel, proving
injectivity. Whenever $Tx=r(a)$, the image is $q(r(a))=q(Tx)=\pi(x)$.

Finally, `classDet_collapse` computes the determinant of $x$ on the class
sums. In `restrict_det` we drop the zero terms outside the active coordinates
from the dimension-weighted sum for $a$ and reindex the rest using `C.tag`.
By `C.dim` the resulting sum is the class determinant of $r(a)$. If
`B.special = true`, the raw sign condition makes this sum zero, so every
such $x$ belongs to `F.plus`.

The calculation uses the occurrence relations and the common packet quotient
of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, §§1.5–1.6, pp. 20–21,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The presentation and the matching of classes are hypotheses.
