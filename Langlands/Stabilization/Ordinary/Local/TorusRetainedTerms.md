# Local terms at the remaining places

`TorusRetainedTermsStatement` treats one summand of the rational
identity in Arthur, *A stable trace formula III*, §8, Lemma 8.1,
pp. 118–124, away from the three distinguished places. It converts
the local continuity hypothesis into the one on retained tuples in
`TorusPointVanishingStatement`.

Let the Galois extension $E/F$ of number fields split the affine torus
$T$. Fix a family $(\chi_i)$ of characters of $T_E$. A rational point
$y$ is regular here if $\chi_i(y_E)\ne 1$ for every $i$. Let $W$ be
a finite set of finite places of $E$.

For a pair $w\mid v$ put $K=F_v$, $L=E_w$. `TorusNorm.IsLocalTerm`
says that on regular rational points a complex function $e$ satisfies
$e(y)=f(y_K)$ for some function $f$ on $T(K)$ continuous where
$\chi_i(x_L)\ne 1$ for every $i$. This uses the affine point topology.
`TorusNorm.IsRetainedTerm` requires such a representation for some
pair with $w\in W$ or $w$ infinite.

For such an $e$, there exists a function $k$ on all tuples of local
unit values indexed by integral forms on the cocharacter lattice,
retaining the places in $W$ and all infinite places upstairs. The
function is continuous where every form $\langle\chi_i,-\rangle$
has nonidentity value at every retained place. For any regular $y$
represented by an invariant tensor $a$, evaluating $k$ on the
coordinates of the principal idèle tensor of $a$ gives $e(y)$.

This follows by extension in character coordinates at $w$ and
projection onto that component. In particular one can take finite
sums of these representatives without any extension of the original
local functions through singular points.
