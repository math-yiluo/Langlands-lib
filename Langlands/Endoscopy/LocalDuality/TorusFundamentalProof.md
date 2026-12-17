# Torus cocharacters and the algebraic fundamental group

`Langlands.Endoscopy.LocalDuality.torusFundamental` proves
`TorusFundamentalStatement` from `FundamentalClasses`. Let $K$ be a separable
closure of a field $F$ and put $\Gamma=\operatorname{Gal}(K/F)$. For an
$F$-torus $T$ the two bijections are
$$
X_*(T_K) \longrightarrow \pi_1(T), \qquad
\bigl(X_*(T_K)_\Gamma\bigr)_{\mathrm{tors}}
\longrightarrow \bigl(\pi_1(T)_\Gamma\bigr)_{\mathrm{tors}}.
$$
The second map is written multiplicatively in Lean.

## The two bijections

Write $t$ for `wholeTorusChoice`, with inclusion $1_T$, and $c$ for the
chosen presentation of $T$. For any presentation $d$, write $q_d$ for its
quotient projection and $C_{d,d'}$ for comparison with another presentation
of the same group. Then `torusToFundamental` is $C_{t,c}\circ q_t$.

The kernel of $q_t$ is the coroot image by `Submodule.ker_mkQ`. The lemma
`Geometry.Building.Kottwitz.torusChoice_corootImage_eq_bot` makes this image
zero. Indeed, the identity map of the commutative torus kills its derived
subgroup. The pullback defining the preimage torus in the derived cover
therefore gives a trivial map to the maximal torus, hence a zero map on
cocharacters. Thus $q_t$ is injective, and it is surjective as a quotient
map. `algebraicFundamentalGroupComparison` gives bijectivity of $C_{t,c}$.

For the second map, `torsionMap_bijective` constructs the inverse
intertwiner using `IntertwiningMap.ofBijective` and symmetry. The helper
`torsionMap_leftInverse` checks a left inverse on the underlying
coinvariants of each torsion class. Choose a representative $m$ by
`Coinvariants.mk_surjective`. Two applications of `Coinvariants.map_mk`
send its class to the class of $g(f(m))=m$. Applying this argument in both
orders gives the inverse on torsion coinvariants. It applies directly to
`torusToFundamental`, whose equivariance is part of its definition.

## The factorization law

Let $a$ be any presentation of a connected reductive $F$-group $G$, with
maximal torus $A$ and inclusion $i_a$. Let $b$ be the chosen presentation
of $G$. For $f:T\to A$ put $p=i_a\circ f$, and denote the map `mapTo`
for $p$ from presentation $d$ to $b$ by $p_{d,b}$.

Since the inclusion for $t$ is the identity, preservation of identities
and composition by base change shows that $f_K$ gives the required
`IsTorusFactorization` through $a$. Apply `algebraicFundamentalGroupMap`
with presentations $t,b$. Compatibility with changing them to $c,b$ and
$C_{b,b}=1$ give $p_{c,b}\circ C_{t,c}=p_{t,b}$. Evaluating at $q_t(\nu)$
and using the induced map's representative formula for $f_K$ gives
$$
\pi_1(p)\bigl(C_{t,c}(q_t(\nu))\bigr)
= p_{t,b}(q_t(\nu))
= C_{a,b}\bigl(q_a(f_K\circ\nu)\bigr).
$$
This keeps the supplied maximal torus in the formula even when it differs
from the chosen one.
