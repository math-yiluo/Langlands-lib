# Detecting the character product by Weil embeddings

`LeviWeilCriterionStatement` combines the two factorizations in Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), Proposition 6.3.1 and Lemma 6.4.3, pp. 1281–1284,
with (6.2.1), Corollary 6.2.2 and Fact 6.4.4. The criterion for an arbitrary
internal character is a deduction using Theorem 3.4.3 and Lemma 3.4.7,
pp. 1244–1246, and the product in Remark 6.4.6, pp. 1284–1285. The
comparison inputs come from Proposition 5.4.6, p. 1267, §5.5, p. 1274,
and Fact 6.1.7, pp. 1279–1280
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

## Inputs

Let $F$ be a characteristic-zero local field and $K/F$ a finite Galois
extension with the normed algebra structure. Take tori $S,T$ split over
$K$. On $S$ the finite signed data $A,B$ partition $D$, equivariantly and
with labels preserved. On $T$ take a fourth datum $Q$. The intended
choices are the internal, complementary and full roots on a maximal torus
$S$ of a twisted Levi, with $T=M_{\rm ab}$ and $Q$ the orbit datum there.
Assume continuous homomorphisms
$$
m:\widetilde S_A\times_{S(F)}\widetilde S_B\longrightarrow\widetilde S_D,
\qquad g:\widetilde S_B\longrightarrow\widetilde T_Q
$$
with $m$ surjective over $S(F)$. Use continuous χ-data $\chi,\chi'$ for
$D,Q$. For the genuine characters $\beta,\delta_0,\theta_0$ obtained from
$\chi',\chi|_A,\chi$, respectively, assume the normalization
$$
\theta_0(m(x,y))=\delta_0(x)\beta(g(y)).
$$
In the application $m$ is the Baer quotient and $g$ the lift from the
complementary cover to the abelianized cover. The normalization uses
inflation of $\chi'$ to $\chi|_B$ and the product of the two orbit formulas.

Take gauges $a,b,p,c$ on $A,B,D,Q$ with $p$ restricting to $a,b$.
Use the given Tits systems on $A,D,Q$. The topological group $W$ maps
continuously onto $\operatorname{Gal}(K/F)$ by $q$. Require the Artin
family laws for $A,D,Q$ with the same `art` and an ordinary torus
correspondence $L$ for $S$ satisfying induction compatibility for $A,D$.

In the dual coordinates `X` is the ordinary extension of $W$ by the dual
Levi, with splitting and centre identification given by `Y`. Use a lattice
action $\upsilon$ and an intertwiner $f$ to the cocharacters of $T$.
Write $i$ for the dual torus map into the dual Levi. Let $u,v$ be the
internal and full Tits cocycles, $t$ the pullback along $f$ of the cocycle
for $Q$ at $c$. Write $r(w)$ for the image of the χ-cochain on $Q$ in
the centre via `analyticPull f` and `Y.center`. For the supplied Weil
choices on $Q,B$, let $b_\chi$ denote the cochain on $B$ at $b$ for
$\chi|_B$. Assume the complementary comparison
$$
r(w)=i\bigl(z_0\,b_\chi(w)\,{}^{q(w)}z_0^{-1}\bigr)
$$
for some fixed $z_0\in\widehat S$. This uses the dual map to $\widehat S$
from §5 and its identification inside the dual Levi. It leaves the
internal and full cochains to be compared.

The ambient extension `O` is topologically exact. Assume `IsLeviSection`
for the continuous dual inclusion $j$ and section $n$ with central factor
$t$. The two given torus maps $V,V'$ on the Weil pullbacks for $u,v$ are
continuous homomorphisms with $V'$ injective. Suppressing kernel inclusions,
assume their aligned formulas
$$
V(z,w)=i(z)k(w)s(w),\qquad V'(z,w)=j(i(z)k(w))n(w),
\qquad k(1)=1,
$$
where $s$ is the splitting of `X`. These are the pinned inputs. The
statement uses the above comparisons directly and applies to any data
with these properties. It does not construct the root partition, the two
point maps, the inflation comparisons or the pinned sections.

## Conclusions and calculation

There are a normalized $\beta$, genuine correspondences for $A,D$, and
covered embeddings $\alpha$ from the full torus to the Levi and
$\eta$ (`emb`) from the Levi to the ambient group, with $\eta\alpha=V'$.
The underlying ordinary coordinate of $\alpha(z,w)$ is $V(z,w)$.
There is a Weil isomorphism $\tau$ from the ordinary Levi to its twist
by $t$, multiplying on the left by $r(w)$ over $w$. In particular
$$
\eta\tau(d\,s(w))=j(d\,r(w))n(w).
$$
These maps use the pinned factor calculation and the χ-cochain
trivialization of the Weil form. The choice of $\tau$ depends on the data.

For **each** genuine character $\delta$ of the internal cover there is
exactly one genuine $\theta$ of the full cover satisfying
$$
\theta(m(x,y))=\delta(x)\beta(g(y)).
$$
For any $\delta,\theta$, take lifts $\phi,\psi$ of their respective classes
at $a,p$. Put $A_\phi(w)=\phi(w)_{\rm left}$ and
$D_\psi(w)=\psi(w)_{\rm left}$. Each lift gives a unique parameter twist
$l,l'$ from the ordinary torus Weil form to the corresponding covered
form. The character identity is equivalent to each of the following
conditions, each with a single $z\in\widehat S$ independent of the argument.

* For all $w$ one has
  $r(w)i(A_\phi(w))=i(zD_\psi(w){}^{q(w)}z^{-1})$.
* $\tau V l=\operatorname{Ad}(i(z))\circ\alpha l'$.
* $\eta\tau V l=\operatorname{Ad}(j(i(z)))\circ V'l'$.

For the calculation, join an internal Weil choice to the given one for
$B$. The full χ-lift then has left coordinate the internal χ-cochain times
$b_\chi$. Divide $A_\phi$ by the internal χ-cochain and twist both normalized
characters by $L$ of the resulting ordinary cocycle. Their projections
agree on the fibre product. This gives the desired character, unique by
surjectivity, with left coordinate $A_\phi b_\chi$. Equality of parameter
classes amounts to dual torus conjugacy. The comparison for $r$ absorbs
$z_0$ into the conjugator, and injectivity of $i$ follows by evaluating
$V'$ on the kernel. This gives the first criterion in both directions.
The formulas for the twists and $\alpha$ give the second by evaluation
on $(z',w)$, with $z'=1$ sufficient to recover the first. Applying the
injective $\eta$ gives the third. The restriction to torus conjugators
is essential to this argument. No packet assignment is used.
