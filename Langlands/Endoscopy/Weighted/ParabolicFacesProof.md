# Equisingular descent by parabolic faces: proof

`Langlands.Endoscopy.Weighted.Unramified.parabolicFaces` proves
[`ParabolicFacesStatement`](ParabolicFaces.md), the descent of the
equisingular rows in the unit calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.4.1 (1),
pp. 300–301. The conventions and sources are those of the statement page.
The theorem is the conjunction of `orbitUnit`, `faceIntegral`, `faceWeight`
and `orbitRow`, which prove `OrbitUnitStatement`, `FaceIntegralStatement`,
`FaceWeightStatement` and `OrbitRowStatement`. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Notation

For an ordinary form $J$ write $K$ for `J.measure.K`, $dg$ for
`J.measure.μ` and $\mathbf 1_{K\delta}$ for the indicator of `J.coset`. For
a `UnitOrbit` $O$ of $J$ write $p$, $Z$, $\nu_Z$, $\omega$ and $c$ for its
point, subgroup, quotient measure `O.m.ν`, character and scale. Its density
at a weight $v$ on $Z\backslash G$ is
$$
 \rho_v(Zg)=\mathrm{wo}(Zg)\,v(Zg),\qquad
 \mathrm{wo}(Zg)=\omega(g)\,\mathbf 1_{K\delta}(g^{-1}pg),
$$
where $\mathrm{wo}$ is `weightedOrbit` (zero if $\omega$ is nontrivial on
$Z$), and its value is $c\int\rho_v\,d\nu_Z$ (`UnitOrbit.value`). For a
parabolic chart $P$ write $i$, $j$, $U$, $K_P$, $du$, $dk$,
$\mathrm{root}$ and $c_y$ (`P.commutator y`) as on the page of
[`parabolicOrbit`](../SimultaneousTransfer/ParabolicOrbit.md), and
$f_P$ for `P.constant ω f`.

## Continuity of an unramified character

`continuous_units_of_trivial_on_open`: a homomorphism $\omega:G\to\mathbb
C^\times$ that is trivial on an open subgroup $K$ is continuous, and so is
$g\mapsto\omega(g)\in\mathbb C$. Near $1$ it agrees with the constant $1$
on the neighbourhood $K$, so it is continuous at $1$, hence everywhere
(`continuous_of_continuousAt_one`). It applies to the character of a
`UnitOrbit`, which is trivial on the open subgroup $K$ by the field
`unramified`.

## Iwasawa integration with a face weight

`ParabolicChart.integral_weightedOrbit_mul` (in the namespace
`Langlands.Endoscopy.SimultaneousTransfer`) has the chart, measure and
orbit hypotheses of `ParabolicOrbitStatement`, without the discriminant
scalars and the Hausdorff conditions on the twisted spaces, together with
weights $v$ on $H\backslash G$ and $w$ on $A\backslash M$ such that
$$
 v\bigl(H\,i(m)uk\bigr)=w(Am)\qquad(m\in M,\ u\in U,\ k\in K_P).
$$
If $q\mapsto\mathrm{wo}^G(q)\,v(q)$ is $\nu_H$-integrable, it concludes
$$
 \int_{H\backslash G}\mathrm{wo}^G_f\,v\,d\nu_H
 =\bigl(a\,\mathrm{root}(p)\bigr)^{-1}
  \int_{A\backslash M}\mathrm{wo}^M_{f_P}\,w\,d\nu_A,
$$
where $\mathrm{wo}^G_f$ is the weighted orbit function of $f$ at $j(p)$ for
$\omega$ and $\mathrm{wo}^M_{f_P}$ that of $f_P$ at $p$ for
$\omega\circ i$. The ambient point, the Levi character and the two test
functions enter through equations ($p'=j(p)$, $\omega'=\omega\circ i$,
$f_0=f$, $f_1=f_P$), which are substituted at the start; this lets the
lemma be applied to the fields of a `UnitOrbit`.

The proof is that of `parabolicOrbit` with the weights carried along.

* If $\omega$ is nontrivial on $H$, then $\omega\circ i$ is nontrivial on
  $A$, because $e:A\to H$ is surjective with $e(a)=i(a)$. Both weighted
  orbit functions are zero by definition, and so are both sides.
* Otherwise `ParabolicChart.quotientMeasure` writes $\nu_H$ as the image of
  $\nu_A\otimes du\otimes dk$ under $(Am,(u,k))\mapsto H\,i(m)uk$
  (`quotientProductMap`). The integrability hypothesis, `integral_map`,
  `integrable_map_measure` and Fubini (`integral_prod`) turn the left side
  into an iterated integral over $A\backslash M$ and $U\times K_P$.
* For a representative $m$ put $y=m^{-1}pm$ and
  $g(u,k)=\omega(k)\,f(k^{-1}j(y)uk)$. By `ParabolicChart.conj_iuk`,
  triviality of $\omega$ on $U$ and the weight hypothesis, the integrand at
  $(Am,(u,k))$ equals $\omega(i(m))\,w(Am)\,g(c_y(u),k)$. The factor
  $\omega(i(m))\,w(Am)$ does not depend on $(u,k)$. The hypothesis
  `P.Jacobian p a` gives $(c_y)_*du=a^{-1}du$ and
  $\mathrm{root}(y)=\mathrm{root}(p)$, and $g$ is continuous because
  $\omega$ and $f$ are. So the inner integral is
  $$
   \omega(i(m))\,w(Am)\,a^{-1}\int g\,du\,dk
   =\bigl(a\,\mathrm{root}(p)\bigr)^{-1}\,\mathrm{wo}^M_{f_P}(Am)\,w(Am),
  $$
  since $f_P(y)=\mathrm{root}(y)\int g\,du\,dk$. Integrating over
  $A\backslash M$ gives the conclusion.

For $v=w=1$ this is the identity in the proof of `parabolicOrbit` before
the discriminant scalars are cancelled.

## The unit

`orbitUnit`: let $O$ represent the distribution $\gamma$ at the weight
$v$. The topology supplied by `UnitOrbit.Represents` makes the twisted
space topological, and $G$ is Hausdorff and second countable by the fields
of $O$. `parabolicUnit` then gives a Schwartz–Bruhat test $f$ with
underlying function $\mathbf 1_{K\delta}$. By definition
`J.r γ` is the value of `J.J J.measure.μ` at $\mathbf 1_{K\delta}=f$ and
$\gamma$; the orbital formula at $f$ is the value of $O$ at $v$.

## The face integral

`faceIntegral`: the hypothesis `UnitOrbit.IsFace` supplies the topologies,
a `UnitChart` $Q$ from $J$ to $J'$, the identification $i:Z_N\to Z_O$ of
the subgroups with their Haar measures, the Jacobian $a$ and the relations
$p_O=j(p_N)$, $\omega_N=\omega_O\circ i$, $U\le\ker\omega_O$,
$c_O=c_N\,\mathrm{root}(p_N)\,a$ and
$v(Z_O\,i(m)uk)=w(Z_N m)$. `parabolicUnit` applied to $J$ gives the
Schwartz–Bruhat test $f=\mathbf 1_{K\delta}$ and, for the unramified
character $\omega_O$, the normalized constant term
$f_{Q}=\mathbf 1_{K_M\delta_M}$ of the Levi form. The ambient Haar measure
is the Iwasawa image (`Q.iwasawa`), and $\omega_O$ is continuous by the
previous section. `ParabolicChart.integral_weightedOrbit_mul` then gives
$$
 \int\rho_v\,d\nu_{Z_O}
 =\bigl(a\,\mathrm{root}(p_N)\bigr)^{-1}\int\rho_w\,d\nu_{Z_N},
$$
using the integrability hypothesis of the statement. Multiplying by
$c_O=c_N\,\mathrm{root}(p_N)\,a$, with $a>0$ and
$\mathrm{root}(p_N)>0$, gives $O.\mathrm{value}(v)=N.\mathrm{value}(w)$.

## The determinant

Write $\mathfrak a_L$ for `D.flat L` and
$\mathfrak a_M^L=\mathfrak a_M\cap\mathfrak a_L^\perp$ for
`D.relative L`, where $M$ is the bottom element.

`LeviSpaces.relative_inf_orthogonal_relative`: for all $B$ and $L$,
$$
 \mathfrak a_M^L\cap(\mathfrak a_M^B)^\perp=\mathfrak a_B\cap\mathfrak a_L^\perp .
$$
If $x\in\mathfrak a_B\cap\mathfrak a_L^\perp$, then $x\in\mathfrak a_M$
because $\mathfrak a_B\subseteq\mathfrak a_M$, and $x$ is orthogonal to
$\mathfrak a_M^B\subseteq\mathfrak a_B^\perp$. Conversely let
$x\in\mathfrak a_M\cap\mathfrak a_L^\perp$ be orthogonal to
$\mathfrak a_M^B$. The orthogonal decomposition
$\mathfrak a_M=\mathfrak a_B\oplus(\mathfrak a_B^\perp\cap\mathfrak a_M)$
(`Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection`) writes
$x=y+z$. Then $0=\langle z,x\rangle=\langle z,z\rangle$, so $z=0$ and
$x=y\in\mathfrak a_B$.

`LeviSpaces.dFrom_eq_dDescent`: for $B\le R\le H$ and $B\le T\le H$,
`D.dFrom B H R T` equals `dDescent` $(\mathfrak a_R)$ $(\mathfrak a_H)$
$(\mathfrak a_B)$ $(\mathfrak a_T)$, the measure factor of
$$
 \mathfrak a_B\cap\mathfrak a_R^\perp\ \oplus\
 \mathfrak a_B\cap\mathfrak a_T^\perp\ \to\ \mathfrak a_B\cap\mathfrak a_H^\perp .
$$
Both are `measureFactor` of three spaces, and the previous identity
rewrites the spaces of `dFrom` into those of `dDescent`.

## The face weight

`faceWeight`: let $Y$ be a `FaceHeights` structure for $B\le R\le H$ and
$x$ a parameter. Put $a=\mathfrak a_B$ and $b=\mathfrak a_R$, so $b\le a$
since the flats are antitone. `twistedWeight_eq_sum_descent`, with the
root arrangement $\Phi$ of $Y$ on both sides and the theorems
`weightHull` and `WeightProjection.weightProjection` for its two inputs,
applies to the fields `roots`, `middle`, `base`, `positive`, `positive'`,
`projection` and `transverse`. Its central-space condition is equality.
With `center` ($\mathfrak a_H$ is the central space of $\Phi$) it gives
$$
 \mathrm{full}(x)=\sum_{L\in\mathcal L(a)}d(L)\,
 v^{Q_L}(x),
$$
with $d(L)$ the `dDescent` coefficient at $(b,\mathfrak a_H,a,L)$, $Q_L$
the descent section at $L$ and $v^{Q_L}$ the weight of the Levi roots of
$Q_L$ at the heights $S\mapsto\mathrm{small}(x)(Q_L\cup S)$. By the field
`interval` and injectivity of the flats, $T\mapsto\mathfrak a_T$ is a
bijection from $\{T: B\le T\le H\}$ onto $\mathcal L(a)$
(`Finset.sum_image`). On this set $d(\mathfrak a_T)$ is
`D.dFrom B H R T` by `LeviSpaces.dFrom_eq_dDescent`, and
$v^{Q_{\mathfrak a_T}}(x)$ is `Y.face T x`. Off it `D.dFrom B H R T`
vanishes by definition. This gives
$\mathrm{full}(x)=\sum_T d_B^H(R,T)\,\mathrm{face}_T(x)$ over all of
$\iota$.

## The orbital rows

`orbitRow`: the maps $z\mapsto J.r(z_1)$ and
$z\mapsto\sum_T d_B^H(R,T)\,(K_T).r(z_2)$ are complex linear on
`Dist A × Dist A'`, so by `LinearMap.eqOn_span` it suffices that they
agree on `orbitRows`. Let $z$ be a row with ambient orbit $O$ and heights
$Y$, and write $d_T$ for $d_B^H(R,T)$.

* By `orbitUnit`, $J.r(z_1)=c\int\rho_{\mathrm{full}}\,d\nu_Z$.
* By `faceWeight` at every point,
  $\rho_{\mathrm{full}}=\sum_T d_T\,\rho_{\mathrm{face}_T}$. Each summand
  is integrable: it is zero if $d_T=0$, and otherwise the row supplies the
  integrability of $\rho_{\mathrm{face}_T}$. So the integral is
  $\sum_T d_T\int\rho_{\mathrm{face}_T}\,d\nu_Z$
  (`integral_finsetSum`).
* If $d_T=0$ the summand is zero on both sides. Otherwise the row supplies
  a Levi orbit $N_T$ and a weight $w_T$ with `O.IsFace (Y.face T) N_T w_T`
  representing $z_2$ for $K_T$. Then
  $c\int\rho_{\mathrm{face}_T}\,d\nu_Z=O.\mathrm{value}(\mathrm{face}_T)
  =N_T.\mathrm{value}(w_T)=(K_T).r(z_2)$ by `faceIntegral` and
  `orbitUnit`.

## Scope

The theorem proves the four parts exactly as stated. The Jacobian, the
realization of the height systems, the orbital formulas and the
integrability of the contributing face densities enter only as the
hypotheses carried by `UnitOrbit.IsFace`, `FaceHeights`, `UnitOrbit.Represents`
and `orbitRows`; this file does not verify them for actual orbits.
