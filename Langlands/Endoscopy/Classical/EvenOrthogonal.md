# The even orthogonal group in rational and split coordinates

The namespace `Langlands.Endoscopy.EvenOrthogonal` implements a matrix model
for the groups of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (AGIKMS),
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, PDF
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.2, pp. 16–17 for the disconnected group and §A.3, pp. 140–141
for the antidiagonal form, middle swap and descent. The formula for the
rational basis below is derived from that descent. The definitions make
sense over fields in general. Their intended use and the targets in
`EvenOrthogonalStatement` are in characteristic zero. No topology is needed.

## Rational model

Write $n=m+1$ and take $d\in F^\times$. `Half m` is `Option (Fin m)` and
`Index m` consists of left and right copies of this set. In `Space m F`
write $u_i,v_i$ for the coordinates tagged by `some i` on the two sides
and $x,y$ for those tagged by `none`. The symmetric `pairing` is

$$\sum_{i=1}^m(u_i v'_i+v_i u'_i)+2(xx'-d yy').$$

The last two coordinates give the norm plane of $X^2-d$, with the displayed
pairing equal there to the polar form of $x^2-dy^2$. Thus the model fixes a
particular scale on the binary plane. The signed Gram determinant is $4d$,
representing the prescribed class of $d$ modulo squares. The plane is
hyperbolic for square $d$ and anisotropic otherwise. `gram` evaluates `form`
on pairs of coordinate vectors.

`form` uses `EpsilonHermitianForm` with sign $+1$ and identity involution.
`full m d` is its `isometryGroup` of linear equivalences. `matrix` uses
columns and ordinary composition. `det` restricts `LinearEquiv.det` to
this group, with values in $F^\times$, and `special m d` is its kernel.
`reflect` negates $y$ and fixes everything else. `epsilon` bundles this
reflection with the verification that it preserves the pairing. `component`
sends $-1\in\mathbb Z^\times$ to it and $1$ to the identity. The group laws
use the fact that two sign changes cancel. `action` is conjugation on the
normal kernel and `assemble` is the semidirect product homomorphism
$(g,s)\mapsto g\,\mathrm{component}(s)$.

## Comparison with Appendix A.3

Over an extension $K/F$ with $r^2=d$, `changeBasis m r` is the identity
on the $m$ hyperbolic planes and sends $(x,y)$ to $(x+ry,x-ry)$. In the
order `position`, the coordinates are

$$u_1,\ldots,u_m,\quad x+ry,\ x-ry,\quad v_m,\ldots,v_1.$$

Hence the polar matrix in this order is the antidiagonal $J_{2n}$ of
§A.3. `sourceMatrix` conjugates the entrywise extension of `matrix` by
this change of coordinates. Negating $y$ exchanges the middle entries,
which gives exactly `middleSwap`. A Galois automorphism sending $r$ to
$-r$ exchanges the same rows of the change of coordinates, explaining the
conjugation in the source descent condition. The choice here is the
standard $\epsilon$ on p. 141. Other splittings and the adjusted
$\epsilon'$ of p. 142 are outside this model.

`flag m F k` spans the first $k$ left hyperbolic vectors for $0\le k\le m$.
`borel` intersects their flag stabilizers in SO using the Library's
`EpsilonHermitianForm.siegelParabolic` for each subspace. In the nonsplit
case the last space already has maximal isotropic dimension. In the split
case `completion m r` adds the line through $(r,1)$, the first middle
axis in split coordinates. The other choice is `completion m (-r)`.
Conjugation preserves the SO stabilizer even though the two completions
are exchanged. In rank one the common flag consists only of zero.
`binaryDiagonal` writes the torus element with entries $t,t^{-1}$ in
split coordinates.

## Complex group and Galois action

AGIKMS §1.5, pp. 19–20 gives the orthogonal sign and determinant of the
standard parameter, and §E.1, p. 195 uses the disconnected complex dual
in the real case. `dual m` is the split complex SO in the model above
with $d=1$. `dualAction` is the two-element action on it, available for
every discriminant. `twist` pulls it back along a homomorphism $\chi$
from any group to $\mathbb Z^\times$. `standard` maps this semidirect
product to the complex full isometry group by $(g,\gamma)\mapsto
g\,\mathrm{component}(\chi(\gamma))$.

`discrSign d r hr` reads the permutation of the two roots of $X^2-d$ by
$F$-automorphisms of $K$. Its multiplication law uses $\sigma r=\pm r$.
`galoisAction` uses precisely that character in `twist`. This realizes the
last-coordinate sign change on the split torus when the two middle lines
are exchanged. For square $d$ the Galois action is trivial while the
independent component action remains. The construction concerns abstract
groups of points. It makes no pinning comparison or local reciprocity claim.
