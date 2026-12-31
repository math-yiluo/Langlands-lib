# Two presentations of the Levi cover

`LeviWeightComparisonStatement` gives a criterion for comparing the
pullbacks in Definition 6.4.1(1) and a formula for comparing the dual
extensions in Definition 6.4.1(2). The intended application is Fact
6.1.7(2) and Remark 6.2.3 of T. Kaletha, *On L-embeddings and double
covers of tori over local fields*, Amer. J. Math. **148** (2026),
pp. 1280–1281. The comparison uses Constructions 5.4.3 and 5.4.5 and
Proposition 5.4.6, pp. 1266–1268, and the Weil isomorphism of Fact 6.4.4,
pp. 1283–1284 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

Use two finite signed data `D,E` on the same commutative group scheme
$T$ over $F$, with characters over $K$. For the Levi, $T=M_{\rm ab}$.
The first datum has one index per Weyl orbit of complementary roots.
The second uses restrictions to $Z(M)^\circ$ with the corresponding
multiplicities in the labels on $T$. Several orbits can restrict to the
same weight. The two clauses have different inputs, so that the point
comparison can also be used with characters unrelated to χ-data.

## From orbits to weights on points

Assume `D.IsDoubleCover` and `E.IsDoubleCover`. For genuine continuous
characters $\theta$ of the first cover and $\phi$ of the second,

$$
  \theta(x)^2=\phi(y)^2\qquad\text{whenever }p_D(x)=p_E(y)
$$

is equivalent to existence of a unique continuous group isomorphism
$g$ over the identity with $\phi\circ g=\theta$. It preserves both
kernel elements. This criterion is a deduction from the double cover
laws. Indeed, for $x$ choose any $y$ over its projection. The ratio
$\theta(x)/\phi(y)$ is a sign, so multiplying $y$ by this sign produces
the required point. A genuine character is injective on each fibre.
This gives uniqueness, multiplicativity and the inverse by symmetry.
Local sections of the covering projections make the formula continuous
in both directions, since the ratio takes values in the sign subgroup
with its subspace topology. Conversely, two points in a fibre have the
same squared character. In the setting of Proposition 5.4.6(1), the
matched pair from inflation therefore singles out the isomorphism of
Construction 5.4.3. The criterion itself does not prove inflation.

For any map $a:M\to T$ in group schemes, the induced equivalence of
`LeviCover` sends $(x,m)$ to $(g(x),m)$. Its graph consists exactly of
points with equal $M(F)$ coordinates and equal values of the two pulled
back characters. It preserves the signs and the canonical lift of the
kernel of $a$ on points. Given $j:S\to M$ and a lift $b$ of $a\circ j$
from a third torus cover, the two `leviLift` maps agree under the
equivalence when the second lift is $g\circ b$. This last identity is
algebraic and requires only a homomorphism $b$ over the stated base map.
In Lemma 6.4.2 the third datum is for the complementary roots.

## From weights to orbits on the dual side

Assume $K/F$ finite Galois. Take a signed equivariant surjection
$\pi:I\to J$ from the indices of `D` to those of `E` and `IsReduction`
over the identity of $T$. This says that each label of `E` is the sum of
the labels of `D` in its fibre. Choose Tits systems `P,Q`, a gauge $c$
on `E` and an arbitrary gauge $p$ on `D`. Put $p_0=\pi^*c$. Use a
continuous $q:W\to\operatorname{Gal}(K/F)$ from a topological group,
an ordinary dual extension `A` of `X` over $W$ and an intertwiner `f`
from the coefficient module to the cocharacters of $T$. Write $i$ for
`A.center` after `analyticPull f`. In the application this maps the dual
of $M_{\rm ab}$ into the centre of $\widehat M$.

Transport the cocycles for $c,p$ via `adjointCocycle f`, giving $t',t$.
There is a continuous group isomorphism $e$ from the twist by $t'$ to
the twist by $t$, fixing the kernel and the base. It multiplies the
underlying point over $w$ on the left by

$$
 i\big(s_{p_0/p}(q(w))\big),
$$

included into `X`, where $s$ is `D.gaugeChange`. This formula is the
identity in compatible coordinates. Indeed the $+,-,+$ index condition
for $p_0$ is constant on fibres. Regrouping the sign products by the
fibre-sum hypothesis identifies the cocycles for $c,p_0$. The ordinary
gauge differential from `TitsSystem.Coherent` then gives the transition
after applying `analyticPull f`, by equivariance. This yields $e$ by the
central transition law of `CoveredLGroup` before choosing any χ-data.

Finally assume $q$ surjective, with a common Artin family, and take
continuous χ-data $\chi,\beta$ on `D,E`. Assume the cochain equality
up to a boundary of Proposition 5.4.6(2) for **one** pair of Weil choices
at $p_0,c$. For arbitrary choices at $p,c$, there are Weil isomorphisms
$\tau,\tau'$ from the ordinary extension, multiplying on the left by
$i$ applied to the respective χ-cochains. For some single $z$ in the
dual torus of $T$,

$$
 \tau(x)=\operatorname{Ad}(i(z))\big(e(\tau'(x))\big)
 \qquad(x\in X).
$$

To see the formula, change the representatives in the two cochains
using `chiParameter` and use the gauge correction on `D`. The correction
is precisely the multiplier of $e$. The three boundary terms combine
in the commutative torus, with the change on `E` inverted. Equivariance
of $i$ turns the resulting boundary into conjugation, using the action
of `A` on its centre. This is the compatibility of the two choices in
Fact 6.4.4 under the stated §5 input.
