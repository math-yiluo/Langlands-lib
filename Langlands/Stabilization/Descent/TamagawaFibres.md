# The subgroup of descent classes and the fibres of abelianization

`Langlands.Stabilization.Descent.TamagawaFibresStatement` gives a conditional
form of the subgroup assertion of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.5, pp. 878–881, and the comparison
VII.7.12(7)–(8), (13), pp. 906–907.

## Cohomology and maps

The global pointed set $H$ and the factors of the product $X$ at the finite
set $V$ are first cohomology with locally constant cocycles. The maps $c$
and $d_i$ come from equivariant homomorphisms with central image, for the
inclusions of the global and local centres in the application. The given
restriction homomorphisms on central cohomology commute with these maps and
localization `loc`. The trivial tuple $x_0$ is the image of the local identity
classes.

The following table gives the intended interpretation of the other groups
and pointed sets. The maps involving them and their stated properties are
inputs.

| Lean | Cohomology for VII.7.12 | Maps |
| --- | --- | --- |
| `A` | $H^1_{ab}(F;I^\star)$ | global abelianization $a:H\to A$ |
| `G`, `R` | $H^1_{ab}(F;G)$ and $H^1(F;G)$ | $m:A\to G$ and $b:H\to R$ |
| `S` | $H^1_{ab}(F_V;I^\star)$ | $l:A\to S$ and $p:X\to S$ |
| `D`, `Y` | abelianized and ordinary cohomology of $I^\star$ away from $V$ | $r:A\to D$, `out` from $H$ to $Y$, and $q:Y\to D$ |

Here $K\le D$ is the integral subgroup. Abelianization is multiplicative
on central classes in the sense that $a\circ c$ is multiplicative. The
localization squares commute, the local abelianizations preserve the base
points, and $q$ is bijective. The lifting hypothesis is surjectivity of
$H\to A\times_S X$ in VII.7.12(12). We also assume the criterion of
VII.7.5(12) for $b(h)$ to be trivial under the local conditions, and the
containment of $U$ in the central image used on p. 881.

## Conclusions

The set $U$ consists of classes $h$ with $m(a(h))=1$, trivial localization
on $V$ and $r(a(h))\in K$. It is the image of a subgroup of the quotient
of central cohomology by the kernel of $c$, under the injection induced by
$c$. The restricted abelianization $\pi$ maps $U$ onto

$$
U_{ab}=\ker m\cap\ker l\cap r^{-1}(K).
$$

Each fibre is equivalent to the fibre above the identity. This follows
from the group structure on central classes. Put $B_{ab}=U_{ab}\cap\ker l
\cap\ker r$. The classes $B$ trivial in the ambient pointed set $R$ and
at all places are precisely the inverse image of $B_{ab}$ in $U$.
The resulting count is

$$
|U|\,|B_{ab}|=|U_{ab}|\,|B|.
$$

This is (13) after clearing denominators in the finite application. Lean
uses `Nat.card`, with value zero for infinite types. The statement does
not assert finiteness or the arithmetic inputs above.
