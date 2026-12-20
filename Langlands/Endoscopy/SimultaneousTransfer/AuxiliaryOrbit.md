# Parabolic descent of individual auxiliary orbital integrals: proof

`Langlands.Endoscopy.SimultaneousTransfer.auxiliaryOrbit` proves
[`AuxiliaryOrbitStatement`](AuxiliaryLevi.md):

```
theorem Langlands.Endoscopy.SimultaneousTransfer.auxiliaryOrbit :
    AuxiliaryOrbitStatement.{u}
```

The conventions and sources (Mœglin–Waldspurger vol. 1, I.2.4 and I.3.1;
Waldspurger 2012, §5.4) are those of the statement page
[AuxiliaryLevi](AuxiliaryLevi.md). Let $F$ be a nonarchimedean local field of
characteristic zero, $E$ an auxiliary datum $\pi:J\to H$ and $B$ an auxiliary
datum $\pi:N\to M$ ([Auxiliary](Auxiliary.md)), $L$ compatible Levi
coordinates (`AuxiliaryLevi E B`), and $S$, $T$ choices of measures, actions
and centralizer models for $E$ and $B$ ([Stable](Stable.md)). Write $j$, $i$
for the downstairs chart `L.down.chart` (from the twisted space of $M$ to that
of $H$) and $j_1$ for the upstairs map `L.up.chart.j`. Write $\delta\cdot x$
for the right action of `rationalTwist`, so $\delta\cdot x=\delta\,\varphi(x)$
upstairs and $\delta\cdot x=\delta\,\theta(x)$ downstairs, and $p^x$ for twisted
conjugation. Write $x * p$ for `S.action.act x p` and `T.action.act x p`:
conjugation through an arbitrary lift.

Assume `AuxiliaryTorusStatement`, `LeviJacobianStatement` and
`LeviDiscriminantStatement`, the hypotheses `L.Measures S T`, convergence on
both sides, a common regular point $y$ (`p : L.up.regular`), an upstairs test
$f$ and a Levi test $g$ with $g(y')$ equal to `L.constant S f y'` for every
$y'$. The theorem gives
$$
 T.\mathrm{normalized}(y)(g)=S.\mathrm{normalized}(j_1(y))(f).
$$
The hypothesis `L.SameCharacter S T` is a binder of the statement that the
proof does not use: the identity holds for any $g$ with the stated values.

## Lemmas on the central extension

- [`Auxiliary.project_right`](AuxiliaryTest.md):
  $\pi(\delta\cdot x)=\pi(\delta)\cdot\pi(x)$. The projection is a
  homomorphism on rational points and
  $\pi\circ\varphi=\theta\circ\pi$ by the field `intertwines`.
- `Auxiliary.Action.continuous_act₂`: $(x,p)\mapsto x*p$ is jointly
  continuous on $H(F)\times J(F)$. The fields `surjective` and `openMap`,
  with `Auxiliary.continuous_project`, make $\pi$ an open quotient map, so
  $\pi\times\mathrm{id}$ is one too (`IsOpenQuotientMap.prodMap`). Its
  composite with the action is $(y,p)\mapsto p^y=y^{-1}p\,\varphi(y)$, by
  the field `lifted`, and this map is continuous.

## Lemmas on the Levi coordinates

The namespace `AuxiliaryLevi` contains five lemmas.

- `project_i`: $\pi(i_1(n))=i(\pi(n))$ for $n\in N(F)$. This is the field
  `inclusion` on rational points, through the fields `points` of both
  coordinates.
- `act_i`: $i(m)*j_1(y)=j_1(m*y)$ for $m\in M(F)$ and $y\in N(F)$. Write
  $m=\pi(n)$ (field `surjective` of the action of $B$). By `project_i` and the
  field `lifted` of both actions, the claim becomes
  $j_1(y)^{i_1(n)}=j_1(y^n)$, which is `ParabolicChart.conj_i` upstairs.
- `radical_ext`: two points $v,w$ of the upstairs radical $U_1(F)$ with
  $\pi(v)=\pi(w)$ are equal. Indeed $v$ is the lift of the point $v'$ of
  `L.radical.symm v`, so $\pi(v)=v'$ by the field `sectionU`, and likewise
  for $w$; then $v'=w'$, hence $v=w$.
- `commutator_radical`: for $u\in U(F)$ with lift $u_1$ (the field
  `radical`), the upstairs commutator coordinate
  $c^1_y(u_1)$ (`L.up.chart.commutator`) is the lift of the downstairs one,
  $c_{\pi(y)}(u)$. By `radical_ext` it suffices to compare projections.
  Apply $\pi$ to `ParabolicChart.conj_U` upstairs,
  $j_1(y)^{u_1}=j_1(y)\cdot c^1_y(u_1)$. The left side projects to
  $j(\pi y)^{u}$ by `Auxiliary.project_conj`, `sectionU` and the field
  `project`, and this is $j(\pi y)\cdot c_{\pi y}(u)$ by `conj_U`
  downstairs. The right side projects to $j(\pi y)\cdot\pi(c^1_y(u_1))$ by
  `project_right`. The right action is injective in the group variable.
- `act_radical`: $u*j_1(y)=j_1(y)\cdot\bigl(c_{\pi(y)}(u)\bigr)_1$. Since
  $u=\pi(u_1)$, the field `lifted` gives $j_1(y)^{u_1}$, and `conj_U`
  upstairs with `commutator_radical` finishes.

## The main computation

**Scalars.** `AuxiliaryLevi.toral` supplies `L.down.Toral` at
$y_0=\pi(y)$. `LeviJacobianStatement` for `L.down` then gives
$\mathrm{root}^2=\mathrm{modulus}$ and `L.down.chart.Jacobian` $y_0$ $a$ with
$a=$ `L.down.jac` $y_0$. `LeviDiscriminantStatement` gives
$$
 d_H\bigl(j(y_0)\bigr)=d_M(y_0)\,\mathrm{root}(y_0)\,a,
$$
where $d$ is `sqrtDiscriminant` and the square root of the modulus is
rewritten as $\mathrm{root}(y_0)$. Both $a$ and $\mathrm{root}(y_0)$ are
positive. The field `project` gives $\pi(j_1(y))=j(y_0)$, so the
discriminant of `S.normalized` at $j_1(y)$ is $d_H(j(y_0))$.

**Quotient measure.** Let $A$ and $H'$ be the neutral centralizer subgroups
of `T.projection y` and `S.projection (j₁ y)`. The field `common` of
`L.Measures S T` gives the isomorphism $e:A\to H'$ with $e(a)=i(a)$ and
transported Haar measures, and the field `iwasawa` the Iwasawa convention
downstairs. `ParabolicChart.quotientMeasure` gives
$\nu_{H'}=q_*(\nu_A\otimes du\otimes dk)$ with
$q(Am,(u,k))=H'\,i(m)uk$. As in the proof of `parabolicOrbit`
([ParabolicOrbit](ParabolicOrbit.md)), integrability of the ambient orbit
function $R_S(H'x)=f(x*j_1(y))$ (hypothesis $h$), `integrable_map_measure`,
`integral_map` and Fubini (`integral_prod`) give
$$
 \int_{H'\backslash H}R_S\,d\nu_{H'}=\int_{A\backslash M}\int_{U\times K}
 R_S\bigl(q(Am,(u,k))\bigr)\,du\,dk\,d\nu_A(Am).
$$

**Inner integral.** Fix $m\in M(F)$ and put $y'=m*y\in N(F)$. The
projection of $y'$ is $y_0^m$ (field `projects`). By the action law
$(xz)*p=z*(x*p)$ (field `mul`), `act_i` and `act_radical`, pointwise on
$U\times K$:
$$
 R_S\bigl(q(Am,(u,k))\bigr)=f\bigl((i(m)uk)*j_1(y)\bigr)
 =f\bigl(k*(u*j_1(y'))\bigr)
 =G\bigl(c_{y_0^m}(u),k\bigr),\qquad
 G(v,k)=f\bigl(k*(j_1(y')\cdot v_1)\bigr),
$$
where $v_1$ is the lift of $v\in U(F)$.
The function $G$ is continuous: $f$ is locally constant, the action is
jointly continuous by `continuous_act₂`, the right action is continuous by
`L.up.chart.ambient`, and the radical lift is a homeomorphism. The hypothesis
`L.down.chart.Jacobian`, applied to $m$, gives
$(c_{y_0^m})_*du=a^{-1}du$ and $\mathrm{root}(y_0^m)=\mathrm{root}(y_0)$, so
(`Measure.map_prod_map`, `Measure.prod_smul_left`)
$$
 \int_{U\times K}R_S\bigl(q(Am,(u,k))\bigr)\,du\,dk=a^{-1}\int_{U\times K}G\,du\,dk.
$$
The Levi orbit function is $R_T(Am)=g(m*y)$, and by hypothesis and the
definition of `AuxiliaryLevi.constant`,
$g(y')=\mathrm{root}(y_0^m)\int_{U\times K}G\,du\,dk$. Hence the inner
integral is $(a\,\mathrm{root}(y_0))^{-1}R_T(Am)$ at every point of
$A\backslash M$.

**Conclusion.** Integrating over $A\backslash M$ and using the scalar
identity,
$$
 d_H(j(y_0))\int R_S\,d\nu_{H'}
 =d_M(y_0)\,\mathrm{root}(y_0)\,a\,(a\,\mathrm{root}(y_0))^{-1}\int R_T\,d\nu_A
 =d_M(y_0)\int R_T\,d\nu_A,
$$
which is the statement after unfolding `Stable.normalized`.

## Scope

The proof uses only the hypotheses of the statement and does not need
integrability of the Levi orbit function, since the two integrands over
$A\backslash M$ agree everywhere up to the constant
$(a\,\mathrm{root}(y_0))^{-1}$. It compares individual orbital integrals; the
passage to stable sums is not part of this file.
