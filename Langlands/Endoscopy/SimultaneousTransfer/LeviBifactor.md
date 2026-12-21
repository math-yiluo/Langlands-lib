# Restricting a relative transfer factor to a Levi

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1–2 (pp. 28–33), use the bifactor with $\Delta_{IV}$ omitted.
In I.3.3 (p. 60) the Levi bifactor agrees with the ambient bifactor on the
common locus. The following sufficient conditions for this comparison come
from examining the two parts of the [bifactor formula](Bifactor.md) separately.
They are an internal criterion. Applying it to endoscopic data requires
constructing the orbit identifications and the maps of complexes.

Let $b,B$ be bifactors over the same nonarchimedean local field $F$, on
sets $D,E$ of matching pairs. Let $R\subset D\times E$ describe how pairs
are related. For the [Levi comparison](LeviMatching.md) one can take
`LeviMatching.ExtendsPair` as $R$.

* For each $xRy$, `RootRestriction` embeds the orbits of $b$ at $x$ into
  those of $B$ at $y$. On each retained orbit `Transport` identifies the
  two fields by an $F$-algebra isomorphism preserving the type flag, dual
  norm, norm, $a$-datum and character. The omitted orbits carry an involution.
  A fixed point has trivial character or dual norm $1$. The contributions
  of the two members of each two-cycle multiply to $1$.
* For every $xRy$ and $x'Ry'$, write $p=b.\mathrm{cycles}(x,x')$ and
  $q=B.\mathrm{cycles}(y,y')$. In `PairingRestriction` there are maps
  $f:X_p\to X_q$ and $g:Y_q\to Y_p$ of [torus complexes](../Principal/TorusComplex.md)
  adjoint for the supplied pairings on cycles. Up to multiplication by
  boundaries, the geometric representative for $q$ is the image under $f$
  of that for $p$, and the dual representative for $p$ is the image under
  $g$ of that for $q$.

`LeviBifactorStatement` asserts under these assumptions that
$$b.\mathrm{relative}(x,x')=B.\mathrm{relative}(y,y')\qquad(xRy,\ x'Ry').$$
Moreover, if $\delta,\Delta$ are factors for $b,B$ respectively and
$\delta(x_0)=c\Delta(y_0)$ for some $x_0Ry_0$ and $c\in\mathbb C^\times$,
then $\delta(x)=c\Delta(y)$ for every $xRy$. In particular $c=1$ gives
agreement with a common normalization. The relative assertion requires no
base point and covers the empty relation as well.
