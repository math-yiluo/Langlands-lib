# Rational pullback modulo a central subgroup

`Langlands.Endoscopy.RationalPullback.Central.centralPullback` proves
[`CentralPullbackStatement`](CentralPullbackStatement.md). The proof forms
the conjunction of four theorems at the same universe level. Each theorem
retains its own hypotheses on the section, characters and measure.

Write $Y=\Gamma\backslash G$ and let $s$ be a section of $\pi:Y\to Q$.
The [section model](CentralPullback.md) writes $y=s(\pi y)c_s(y)$ with
$c_s(y)\in A$ and sets $p_s(y)=\chi(c_s(y))$.

1. [`coordinates`](CentralPullbackCoordinates.md) reconstructs an equivariant
   function from its restriction $f$ by $\bar\phi(y)=p_s(y)f(\pi y)$.
   The phase is well defined because $\chi$ kills $A\cap\Gamma$. This gives
   a bijection for actual functions. Passing to $L^2(Q,\nu)$ identifies
   restrictions that agree almost everywhere, and every vector has an
   equivariant representative.
2. [`unitaryAction`](CentralPullbackAction.md) uses the measurable section
   and phase, measurable projection, continuous weight and invariant base
   measure with $Y$ Borel. For $t=\bar\theta^{-1}(s(q)a)$ the twisted
   pullback sends $v$ to $q\mapsto\bar\omega(t)p_s(t)v(\pi t)$ almost
   everywhere. The base transformation preserves measure and has a measurable
   inverse, and the multiplier has modulus one. The resulting unitary and the
   ordinary translations satisfy the action laws on representatives. In
   particular the twist is independent of $d\in\Gamma$ and satisfies
   $T_d(xa\theta(y))=\omega(y)R(x)T_d(a)R(y)$.
3. [`changeSection`](CentralPullbackChange.md) compares two measurable
   sections over the same projection and measure. Evaluating reconstruction
   at $s'(q)$ multiplies $f(q)$ by $b(q)=p_s(s'(q))$. The base map
   $F_a(q)=\pi t$ stays fixed and the twisted multipliers satisfy
   $m'_a(q)b(F_a(q))=b(q)m_a(q)$. Thus multiplication by $b$ intertwines
   the twists, and the analogous phase identity intertwines the translations.
4. [`trivialCenter`](CentralPullbackTrivial.md) takes $A=\{1\}$ and the
   identity section. The phase is one. With right translations and inverse
   twisting measure preserving, any realization has $R(x)=R_0(x)$ and,
   for $\omega=1$, $T_d(a)=R_0(a)I_\theta$. These comparisons allow any
   measurable structure on $Y$. For Borel $Y$ and continuous $\omega$,
   the formula is $T_d(a)=R_0(a)I_\theta M_\omega$, since the weight and
   the input vector are evaluated at the same twisted point.
