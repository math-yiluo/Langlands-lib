# Proof of the spherical test identities

`Langlands.Endoscopy.Transfer.Spherical.sphericalTests` proves
`Langlands.Endoscopy.Transfer.Spherical.SphericalTestsStatement`, stated in
[Spherical](Spherical.md). It covers the identity of the source corner, existence and
uniqueness of the twisted right source action, existence and uniqueness of the auxiliary
unit and of the package of its two actions, the values at the unit, and the comparison for
twist-invariant functions. The hypothesis `CharZero F` in the statement is not used. No
fundamental lemma or matching result is used.

Three general lemmas are used throughout. Let $X$ be a topological group, $L\subset X$ a
compact open subgroup and $\mu$ a Haar measure with $\mu(L)=1$.

- `locally_of_right`: a function on $X$ that is right invariant under an open subgroup is
  locally constant.
- `one_apply`: the unit of `HeckeAlgebra.Corner` $\mu$ $L$ is the indicator $1_L$. This
  follows from `HeckeAlgebra.Corner.doubleCoset_one`,
  `HeckeAlgebra.Corner.doubleCoset_apply_of_mass_one` and
  `TestFunction.doubleCosetSet_one`.
- `integral_level`: if $f$ is constant $c$ on $L$ and zero off $L$, then
  $\int f\,d\mu=c$, since $f=c\,1_L$.

The twist $\alpha$ acts on rational points through the topological group automorphism
`iso α`, built from `rationalPoints.mapEquiv α` and continuity of the rational point map.

## Source tests

Let $U$ be a `SourceLevel` with level $K$, Haar measure $dg$ and character $\omega$.

**Unit and left action.** `one_apply` gives $U.\mathrm{test}(1)=1_K$. The product in the
corner is convolution, so writing $h=h\cdot 1$ gives
$U.\mathrm{test}(h)(y)=\int h(x)\,1(x^{-1}y)\,dx$ by definition.

**The right action.** `SourceLevel.rightTest` sends $h$ to the function
$$
 y\longmapsto \omega(\alpha^{-1}(y))^{-1}\,h(\alpha^{-1}(y)).
$$
This function is right $K$-invariant: $\alpha^{-1}$ preserves $K$, $\omega$ is trivial on
$K$ and $h$ is right $K$-invariant. By `locally_of_right` it is therefore locally constant.
It has compact support because the support of $h$ is compact and $\alpha^{-1}$ is a
homeomorphism. So it is a Schwartz–Bruhat function. Linearity holds pointwise.

`SourceLevel.rightFormula` checks the formula of `SourceLevel.RightAction`. Put
$z=\alpha^{-1}(y)$ and replace $x$ by $xz$ using right invariance of $dg$
(`integral_mul_right_eq_self`). The integrand becomes
$$
 1_K\bigl(y\,\alpha(xz)^{-1}\bigr)\,\omega(xz)^{-1}h(xz)
 =1_K\bigl(\alpha(x)^{-1}\bigr)\,\omega(x)^{-1}\omega(z)^{-1}h(xz).
$$
For $x\in K$ this equals $\omega(z)^{-1}h(z)$, since $\omega(x)=1$ and $h$ is left
$K$-invariant. For $x\notin K$ it vanishes, since $\alpha$ preserves $K$. Now
`integral_level` gives the value $\omega(z)^{-1}h(z)$. `SourceLevel.rightUnique` shows that
any linear map satisfying `RightAction` equals `rightTest`, because both have the same
value at every point. This proves existence and uniqueness. Every such map therefore
satisfies the stated pointwise formula. `SourceLevel.rightOne` compares indicators to show
that the image of the unit is $1_K$: $z\in K$ exactly when $y\in K$, and $\omega(z)=1$ there.

## Auxiliary unit

Let $V$ be an `AuxiliaryLevel` with subgroup $L$, Haar measure $dj$, central embedding
$i=$ `E.includeCenter` and character $\chi$. `AuxiliaryLevel.rule` is the condition on
$f\colon J(F)\to\mathbb C$:

1. $f(i(c)z)=\chi(c)^{-1}$ for all $c$ and all $z\in L$;
2. $f(y)\ne0$ only for $y\in i(C(F))L$.

`existsRule` defines $f(y)=\chi(c)^{-1}$ for a chosen decomposition $y=i(c)w$ with
$w\in L$, and $f(y)=0$ when no decomposition exists. This is well defined. If
$i(c)z=i(c')w$ with $z,w\in L$, then $i(c'^{-1}c)=wz^{-1}\in L$, so $\chi(c'^{-1}c)=1$ by
`AuxiliaryLevel.trivial`. `rule_ext` shows that the rule determines $f$: on $i(C(F))L$ by
condition 1, and elsewhere by condition 2.

`bi` shows that a function satisfying the rule is left and right $L$-invariant. Its
translates $y\mapsto f(yk)$ and $y\mapsto f(ky)$ by $k\in L$ again satisfy the rule; the
left translate uses that $i(c)$ is central. By `rule_ext` they equal $f$.

`unitExists` shows that $f$ lies in `E.testSpace S.χ`:

- it is locally constant by right $L$-invariance and `locally_of_right`;
- it satisfies the central law $f(i(c)y)=\chi(c)^{-1}f(y)$, checked separately on and off
  $i(C(F))L$;
- its projected support lies in the compact set $\mathrm{pr}(L)$, because the projection
  kills $i(C(F))$ (`S.action.kernel`).

The rule gives $f=1$ on $L$ (take $c=1$) and the support condition, so $f$ is a unit in
the sense of `AuxiliaryLevel.IsUnit`. Conversely, every unit $g$ satisfies the rule
(`ruleOfUnit`): its central law and $g=1$ on $L$ give condition 1. Uniqueness then follows
from `rule_ext`.

## The two auxiliary actions

Fix the unit $u$. For a topological group automorphism $a$ of $J(F)$, `conv` defines
$$
 C_a(h)(y)=\int_{J(F)} h(x)\,u\bigl(a(x)^{-1}y\bigr)\,dx .
$$
The integrand is continuous with compact support in $x$ (`integrable`), so $C_a$ is
linear. $C_a(h)$ lies in the auxiliary test space:

- it is right $L$-invariant, hence locally constant, because $u$ is;
- it has the central law, because $i(c)$ commutes with $a(x)^{-1}$;
- its projected support lies in the compact product of $\mathrm{pr}(a(\operatorname{supp} h))$
  with a compact set containing the projected support of $u$.

`convOne` shows $C_a(1)=u$ whenever $a$ preserves $L$. The integrand is $u(y)$ for $x\in L$
by left $L$-invariance of $u$, and zero otherwise, so `integral_level` applies.

The left action is $C_{\mathrm{id}}$, whose formula is the definition. The right action is
$C_\varphi$, with $\varphi$ acting through `iso φ`. `switched` proves the stated right
formula for any $a$ that preserves $L$ and fixes $i(C(F))$. Put $g=a^{-1}(y)$ and change
variables $x\mapsto gxg^{-1}$, using left and right invariance of $dj$. Since
$a(gxg^{-1})^{-1}y=y\,a(x)^{-1}$, the integrand becomes
$h(gxg^{-1})\,u(y\,a(x)^{-1})$. Where $u(y\,a(x)^{-1})\ne0$, write
$y\,a(x)^{-1}=i(c)k$ with $k\in L$. Applying $a^{-1}$ gives $gx^{-1}=i(c)\,a^{-1}(k)$ with
$a^{-1}(k)\in L$. By `conjInvariant`, conjugating $x$ by $g$ then has the effect of
conjugating it by an element of $L$, which leaves $h(x)$ unchanged since $h$ is
bi-invariant. This gives
$$
 C_a(h)(y)=\int_{J(F)} u\bigl(y\,a(x)^{-1}\bigr)\,h(x)\,dx .
$$
`actions` assembles the package from $C_{\mathrm{id}}$ and $C_\varphi$, using
`AuxiliaryLevel.preserves` and `AuxiliaryLevel.fixes`. `unique` proves that `Actions V` is
a subsingleton: the unit is unique, and the two maps are determined by their integral
formulas.

**Twist-invariant functions.** `map_eq` shows that pushing $dj$ forward by $a$ gives $dj$
when $a$ preserves $L$. The Haar character `mulEquivHaarChar a` is computed on $L$
(`mulEquivHaarChar_smul_preimage`), where both measures give mass one, so it equals $1$.
If moreover $h\circ a=h$, `invariant` changes variables by $a$ in the integral defining
$C_{\mathrm{id}}(h)$ (`integral_map`) and obtains $C_{\mathrm{id}}(h)=C_a(h)$.

## Assembly

`sphericalTests` proves the source part with `one_apply`, the unit identity $h\cdot1=h$,
`rightTest` with `rightFormula` and `rightUnique`, and `rightOne`. For the auxiliary part,
`unitExists` gives the unique unit and `actions` gives a package. `unique` reduces an
arbitrary package $A$ to the constructed one. For that package, `convOne` with $a$ the
identity and with $a=\varphi$ gives $A_l(1)=A_r(1)=u$, and `invariant` with $a=\varphi$
gives $A_l(h)=A_r(h)$ for $\varphi$-invariant $h$.
