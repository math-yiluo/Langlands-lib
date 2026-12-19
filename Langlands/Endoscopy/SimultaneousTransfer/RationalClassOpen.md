# Proof: rational twisted classes are relatively open in the geometric class

`Langlands.Endoscopy.SimultaneousTransfer.rationalClassOpen` proves
`RationalClassOpenStatement.{u}` of [GeometricClass](GeometricClass.md) for
every universe `u`. Thus let $F$ be a nonarchimedean local field of
characteristic zero, $G$ an affine connected reductive group over $F$ that is
locally of finite type, $\theta$ an automorphism of $G$ and $p\in G(F)$. Write
$x\cdot y = x^{-1}y\,\theta(x)$ for twisted conjugation
(`(rationalTwist θ).conj x y`). Then there is an open $U\subseteq G(F)$ with
$$U\cap \texttt{geometricClass}\ \theta\ p = \{x\cdot p : x\in G(F)\}.$$
The topology on $G(F)$ is `rationalPointTopology`, installed by the scoped
instances of `PointInstances`. No semisimplicity or finiteness hypothesis on
$\theta$ or $p$ is used.

The statement is a special case of Platonov–Rapinchuk–Rapinchuk, *Algebraic
Groups and Number Theory*, vol. I, 2nd ed., Corollary 3.9, as explained in
[GeometricClass](GeometricClass.md). The Lean proof does not construct the
orbit of $p$ as a variety. It replaces the orbit by the schematic image of the
orbit morphism, described by the image of its comorphism, and uses generic
smoothness in characteristic zero, openness of smooth maps on points over a
local field, Zariski density of $G(F)$ in $G$, and translation by twisted
conjugation.

## Notation

$A$ is the coordinate ring `AffineCoordinateRing F G.X`, the global sections
of the underlying scheme of $G$. For an $F$-algebra $C$, `AlgPoint F C F` is
the set of $F$-algebra maps $C\to F$ with the evaluation topology, and
`AlgPoint.precomp φ` is restriction of points along an algebra map $\varphi$.
`affineRationalPointHomeomorph F G.X` is the Library's homeomorphism from
$G(F)$ with `rationalPointTopology` onto `AlgPoint F A F`. Its values are
computed only by rewriting with `affineRationalPointHomeomorph_apply` and
`affineRationalPoint_natural`; otherwise the proof uses only that it is a
homeomorphism (continuity, injectivity and its inverse).

## Step 1: generic smoothness

`exists_smooth_away_of_charZero`: let $K$ be a field of characteristic zero,
$A$ a finitely generated $K$-algebra that is a domain, and $B$ a noetherian
domain with $K\to B\to A$ and $B\to A$ injective. Then there is $f\ne 0$ in $A$
with $A_f$ smooth over $B$.

Proof. $A$ is of finite type over $B$, hence of finite presentation because
$B$ is noetherian. Let $L=A_{(0)}$ be the fraction field of $A$; the injection
$B\to L$ extends to the fraction field $\operatorname{Frac}B$. Then $L$ is
essentially of finite type over $\operatorname{Frac}B$, which has
characteristic zero and so is perfect, so $L$ is formally smooth over
$\operatorname{Frac}B$ (Mathlib's instance
`Algebra.FormallySmooth.of_perfectField`, found by instance search). The localization $B\to\operatorname{Frac}B$ is
formally smooth, so $B\to L$ is formally smooth: $A$ is smooth over $B$ at the
prime $(0)$. Mathlib's `Algebra.IsSmoothAt.exists_notMem_smooth` then gives
$f\notin(0)$ with $A_f$ smooth over $B$.

## Step 2: openness on points

`exists_isOpen_inter_eq_image`: let $F$ be a nonarchimedean local field of
characteristic zero, $C$ and $A$ finitely generated $F$-algebras with $A$ a
domain, and $\varphi:C\to A$ an $F$-algebra map. Then there are $f\ne0$ in $A$
and an open $V\subseteq$ `AlgPoint F C F` with
$$V\cap\{y : y(u)=0 \text{ for all } u\in\ker\varphi\}
  = \varphi^*\{x : x(f)\ne0\}.$$

Proof. Let $B=\varphi(C)$, finitely generated over $F$ and so noetherian, and
$\pi:C\to B$ the surjection. Step 1 gives $f\ne 0$ with $A_f$ smooth over $B$.
The composite $\psi:B\to A\to A_f$ is a smooth ring map, so restriction of
$F$-points along $\psi$ is an open map
(`isOpenMap_precomp_of_smooth_localField`) and its range $O$ is open in the
points of $B$. Restriction along the surjection $\pi$ is a topological
embedding (`AlgPoint.isEmbedding_precomp_of_surjective`), so $O=(\pi^*)^{-1}(V)$
for some open $V$ in the points of $C$.

If $y\in V$ vanishes on $\ker\varphi=\ker\pi$, then $y$ factors as
$y=\pi^*(q)$ (`AlgHom.liftOfSurjective`). Then $q\in O$, so $q=\psi^*(z)$, and
$x=z|_A$ satisfies $x(f)\ne0$ because $f$ is a unit in $A_f$, and
$\varphi^*(x)=y$. Conversely, a point $x$ of $A$ with $x(f)\neq 0$ extends to
$A_f$ (`AlgPoint.range_precomp_localization`, `AlgPoint.unit_powers_iff`),
so $\varphi^*(x)$ lies in $V$, and it vanishes on $\ker\varphi$.

## Step 3: the twisted orbit morphism

`twistedOrbitMap θ p : G.X ⟶ G.X` is
`(𝟙 G.X)⁻¹ * (toUnit G.X ≫ p) * θ.hom.hom.hom`, computed in the group
structure on morphisms into the group object $G$. It is the morphism
$a(g)=g^{-1}p\,\theta(g)$:

- `comp_twistedOrbitMap`: for any $h:Y\to G$ over $F$,
  $h\gg a = h^{-1}\cdot(\text{constant } p)\cdot(h\gg\theta)$.
- `rational_comp_twistedOrbitMap`: for $x\in G(F)$, $x\gg a = x\cdot p$.

Let $\varphi:A\to A$ be its comorphism `affineCoordinatePullback F (twistedOrbitMap θ p)`.
The point is that the rational points of the geometric class lie in the zero
set of $\ker\varphi$:

- `exists_comp_twistedOrbitMap_of_mem_geometricClass`: if
  $y\in\texttt{geometricClass}\ \theta\ p$, the $\bar F$-point of $G$ obtained
  from $y$ by changing coefficients along $F\to\bar F$ equals $z\gg a$ for some
  $\bar F$-point $z$. By definition $e(y)=g^{-1}e(p)\,\bar\theta(g)$ in
  $G_{\bar F}(\bar F)$, where $e$ is `GaloisPointComparison.rationalExtend`. The
  multiplicative equivalence `GaloisPointComparison.baseChangeCoeffEquiv`
  identifies $G_{\bar F}(\bar F)$ with the $\bar F$-points of $G$; it turns the
  base change of $\theta$ into composition with $\theta$
  (`baseChangeCoeffEquiv_map`) and $e(x)$ into $x$ composed with the structure
  map of $\operatorname{Spec}\bar F$
  (`baseChangeCoeffEquiv_rationalExtend_eq_toUnit_comp`, built from
  `baseChangeCoeffEquiv_rationalExtend`). Take $z$ the image of $g$ and apply
  `comp_twistedOrbitMap`.
- `eval_eq_zero_of_mem_geometricClass`: for such $y$ and $u\in\ker\varphi$,
  $y(u)=0$. In coordinates (`affineSchemePointEquiv_changeRing`,
  `affineSchemePointEquiv_natural`) the previous identity says that the image of
  $y(u)$ in $\bar F$ is $z(\varphi(u))=0$, and $F\to\bar F$ is injective.

Two stability facts about the geometric class:

- `rationalExtend_map`: for any field extension $L$ of $F$, scalar extension
  of rational points to $L$ commutes with $\theta$ and its base change to $L$,
  checked after applying the injective `baseChangeCoeffEquiv`.
- `self_mem_geometricClass` ($g=1$) and `conj_mem_geometricClass`: if $y$ is in
  the geometric class of $p$ with witness $g$, then $x\cdot y$ is in it with
  witness $g\,e(x)$, because $e$ is multiplicative and commutes with $\theta$.

## Step 4: density

`exists_eval_ne_zero`: over an infinite field, a nonzero $f\in A$ of an
affine connected reductive group locally of finite type is nonzero at some
rational point. The underlying scheme is smooth and connected, hence integral
(`CharacterLatticeProof.isIntegral_of_smooth`) and reduced; its rational
points are dense (`reductiveRationalPointDensity`); and on a reduced scheme
with dense rational points, rational points detect global functions
(`RationalDensity.rationalPointsDetectFunctions_of_dense`). The value of $f$ at
a rational point is compared with the scheme-theoretic one by
`rationalPointAlgebraHom_apply_appTop`.

## Step 5: translation

- `twistedSpace_conj_one` and `iUnion_preimage_inter_eq_range`: for a twisted
  space over a group $P$ (here $P=G(F)$ acting on $G(F)$), a point $p$, a set
  $Y$ stable under twisted conjugation with $p\in Y$, and a set $W$ such that
  every $y\in W\cap Y$ is a twisted conjugate of $p$ and $x_0\cdot p\in W$ for
  some $x_0$, one has
  $$\Bigl(\bigcup_x \{y : x\cdot y\in W\}\Bigr)\cap Y=\{x\cdot p : x\in P\}.$$
  If $y\in Y$ and $x\cdot y\in W$, then $x\cdot y=x_2\cdot p$ and
  $y=(x_2x^{-1})\cdot p$, using $(ab)\cdot q=b\cdot(a\cdot q)$. Conversely
  $(x_1^{-1}x_0)\cdot(x_1\cdot p)=x_0\cdot p\in W$.
- `affineRationalPointHomeomorph_conj`: in coordinates, $x\cdot p$ is
  $\varphi^*$ of the coordinates of $x$; this is
  `rational_comp_twistedOrbitMap` and `affineRationalPoint_natural`.
- `exists_conj_eq_of_mem`: if $V$ and $D$ satisfy
  $V\cap\{\text{zero set of }\ker\varphi\}=\varphi^*(D)$ and $y$ is in the
  geometric class with coordinates in $V$, then $y=x\cdot p$ for some
  $x\in G(F)$. Its coordinates lie in the zero set by
  `eval_eq_zero_of_mem_geometricClass`, so they equal $\varphi^*(w)$ for some
  point $w$; take $x$ the rational point with coordinates $w$.
- `isOpen_iUnion_conj_preimage`: each map $y\mapsto x\cdot y$ is continuous,
  because $G(F)$ is a topological group (`PointInstances.groupTopology`), so the
  union of the preimages of an open set is open.

## Main proof

$F$ is infinite since it has characteristic zero. The underlying scheme of $G$
is integral as in Step 4, so $A$ is a domain, and $A$ is of finite type over
$F$ (`affineCoordinate_finiteType_iff`). Step 2 applied to the comorphism
$\varphi$ of the twisted orbit morphism gives $f\ne0$ and an open $V$ with
$V\cap\{\text{zero set of }\ker\varphi\}=\varphi^*\{x : x(f)\ne0\}$, and Step 4
gives $x_0\in G(F)$ with $f(x_0)\neq 0$. Let $W\subseteq G(F)$ be the preimage
of $V$ under `affineRationalPointHomeomorph`, which is open, and
$$U=\bigcup_{x\in G(F)}\{y : x\cdot y\in W\},$$
open by `isOpen_iUnion_conj_preimage`. Apply `iUnion_preimage_inter_eq_range`
with $Y$ the geometric class: $Y$ is stable (`conj_mem_geometricClass`) and
contains $p$ (`self_mem_geometricClass`); points of $W\cap Y$ are twisted
conjugates of $p$ (`exists_conj_eq_of_mem`); and $x_0\cdot p\in W$, because its
coordinates are $\varphi^*$ of those of $x_0$, which lie in
$\varphi^*\{x : x(f)\ne 0\}\subseteq V$.
