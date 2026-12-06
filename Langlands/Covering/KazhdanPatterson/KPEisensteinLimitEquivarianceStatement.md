# Equivariance of normalized limits of the continued Eisenstein series

This module states, for the cover of \(GL_r(\mathbb A_K)\) of Kazhdan and
Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.1, p. 113),
that every holomorphic normalization of the continued Eisenstein series at a
point \(\nu_0\) is an intertwining map of the induced representation at
\(\nu_0\). It also derives from this statement the equivariance clause of the
residues at the exceptional points (`IsKPExceptionalResidue`). The module
states the input and does not prove it.

## Setting

The binders are those of `KPExceptionalResidueProperties` in
`KPExceptionalResidueStatement`. Fix the cover given by `D` with the lift
`σ` of \(GL_r(K)\), a genuine quasicharacter \(\omega\) of
`kpPowerCenterPreimage D c` (`IsKPEisensteinCharacter`) with real exponent
\(\lambda\) (`IsKPEisensteinExponent`), and the space
\(\mathcal F_0(\omega)\) = `kpEisensteinSections` of sections. These sections
are continuous, smooth at the archimedean places and of finite level. They need
not be \(K\)-finite. For a section \(f\), `IsFlatBorelFamily` describes the flat
family \(F_\nu\) through \(f\):
\(F_\nu(g) = \exp\langle \nu, H(g)\rangle\, f(g)\), where \(H\) is the Iwasawa
height for the Borel subgroup, so that
\(\exp\langle\nu, H(bk)\rangle = \prod_i \|t_i\|^{\nu_i}\) for \(b\) with
diagonal \((t_1,\dots,t_r)\) and \(k\) in the maximal compact subgroup. In
particular \(F_0 = f\). Let `Eis ν f` and the open set \(U\) satisfy
the two defining properties of the continued Eisenstein series in
`KPExceptionalResidueProperties`:

- where \(\lambda + \operatorname{Re}\nu - \rho\) lies in the open dominant
  chamber, that is, where consecutive coordinates of
  \(\lambda + \operatorname{Re}\nu\) differ by more than \(1\)
  (`IsKPEisensteinDominant`), `Eis ν f` is the Eisenstein series
  `kpEisensteinSeries` of \(F_\nu\);
- for every \(f\) and \(g\), \(\nu \mapsto\) `Eis ν f g` is meromorphic on
  \(\mathbb C^r\) and holomorphic on \(U\), one open dense set for all
  \(f\) and \(g\) (`IsMeromorphicOn`).

## The statement

`KPEisensteinLimitEquivarianceProperties D c hOpen hπ hA σ hσ ε` asserts the
following. Let \(\nu_0 \in \mathbb C^r\) lie in the open positive chamber,
that is, \(\lambda_j + \operatorname{Re}\nu_{0,j} < \lambda_i +
\operatorname{Re}\nu_{0,i}\) for all \(i < j\). Let \(a\) be holomorphic at
\(\nu_0\), and let \(N\) be such that for every \(f \in \mathcal F_0(\omega)\)
and every \(g\) there is a function \(H\) holomorphic at \(\nu_0\) with
\(H(\nu_0) = N(f)(g)\) and
\[
  a(\nu)\,\mathrm{Eis}(\nu, f)(g) = H(\nu)
  \qquad \text{for all } \nu \in U \text{ near } \nu_0 .
\]
Let \(f, f' \in \mathcal F_0(\omega)\), let \(h\) be in the cover, and let
\(F, F'\) be the flat families through \(f, f'\). If
\(F'_{\nu_0} = R(h) F_{\nu_0}\), with \(R\) right translation, then
\(N(f') = R(h)\,N(f)\).

Since \(U\) is dense, \(N(f)(g)\) is determined by the hypothesis: it is the
limit of \(a(\nu)\,\mathrm{Eis}(\nu,f)(g)\) as \(\nu \to \nu_0\) in \(U\).

`KPEisensteinLimitEquivarianceStatement` asserts these properties for the
number field cover built from the Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), its rational splitting
(`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`), and every injective
character \(\varepsilon\) of \(\mu_n(K)\). The binders are copied from
`KPExceptionalResidueStatement`.

## Why it is expected to hold

This statement is derived. Neither source states it in this form. The scalar
hypothesis concerns each flat family separately, while the conclusion compares
\(F'\) with the family \(\nu \mapsto R(h)F_\nu\), which is holomorphic but not
flat. The argument below passes between them using the continuation of
Kazhdan and Patterson, two applications of the Baire category theorem, and the
identity theorem. It needs no clearing factor uniform in the section.

**Input.** Kazhdan and Patterson (§II.1, pp. 108–109) define
\(\mathcal F_0(\omega)\) as the functions on the whole cover that are smooth in
the archimedean component of the maximal compact subgroup, invariant under an
open subgroup of its finite component, and have the given left equivariance.
These are the sections of `kpEisensteinSections`. The smoothness is joint in
all archimedean places. The sections form a trivial holomorphic vector bundle
over the parameters, and \(\mathcal F_0(\Omega)\) denotes its holomorphic
sections over an open set \(\Omega\). The Eisenstein series converges
absolutely on the region \(D\) where consecutive coordinates of \(\lambda +
\operatorname{Re}\nu\) differ by more than \(1\). Theorem II.1.3 (p. 111)
continues it to a meromorphic operator. Its second part reads as follows. Let
\(\Omega_+\) and \(\Omega_+^0\) be the parameters whose real exponent pairs
nonnegatively, respectively positively, with every positive root. Let
\(T_\alpha\) be the set where \(\omega_\alpha^n = \|\cdot\|\). If \(U\) is an
open set containing \(\Omega_+\) and \(f_0 \in \mathcal F_0(U)\), then
\(\prod_{\alpha > 0} L(\|\cdot\|\,\omega_\alpha^n)\,E(g, \omega, f_0)\) is
analytic on \(\Omega_+ - \bigcup_{\alpha>0} T_\alpha\). The argument below uses
this second part as stated, for the flat families through sections of
\(\mathcal F_0(\omega)\). It needs no other property of the continued operator.
Kazhdan and Patterson derive the theorem from the general results of Langlands
and others, which they cite there. Langlands' theory over number fields is
written for functions with finitely many types under the maximal compact
subgroup, while the sections here are only smooth. So the statement relies on
Theorem II.1.3 exactly as Kazhdan and Patterson state it, for all of
\(\mathcal F_0(U)\).

In the coordinates \(\nu\), \(\Omega_+^0\) is the open positive chamber
\(\{\nu : \lambda_j + \operatorname{Re}\nu_j < \lambda_i +
\operatorname{Re}\nu_i \text{ for } i < j\}\). For \(\alpha = \alpha_{ij}\) with
\(i < j\), the character \(\omega_\alpha^n\) is a fixed unitary Hecke character
times \(\|\cdot\|^{n(\lambda_i - \lambda_j + \nu_i - \nu_j)}\). Since
\(\|\cdot\|^s\) is trivial on the idele classes only for \(s = 0\), each
\(T_\alpha\) is empty or one complex affine hyperplane
\(n(\nu_i - \nu_j) = \text{const}\), on which
\(n(\lambda_i - \lambda_j + \operatorname{Re}(\nu_i - \nu_j)) = 1\). On
\(\Omega_+^0\) the real exponent of \(\|\cdot\|\,\omega_\alpha^n\) exceeds
\(1\). So each \(L(\|\cdot\|\,\omega_\alpha^n)\) is given there by an absolutely
convergent Euler product and does not vanish. Let
\[
  \Omega' = \Omega_+^0 - \textstyle\bigcup_{\alpha>0} T_\alpha .
\]
Then the continuation \(E(\nu, F_\nu)(g)\) of the series of a flat family is
holomorphic on \(\Omega'\). The set \(\Omega'\) is connected: \(\Omega_+^0\) is
the tube over an open convex cone, and removing finitely many complex
hyperplanes does not disconnect a connected open set. It contains \(D\): on
\(D\), \(\lambda_i - \lambda_j + \operatorname{Re}(\nu_i - \nu_j) > j - i \ge
1\) for \(i < j\), so \(D \subseteq \Omega_+^0\) and \(D\) meets no
\(T_\alpha\). Since \(\nu_0 \in \Omega_+^0\), there is a ball \(B_0\) about
\(\nu_0\) inside \(\Omega_+^0\), and \(B_0 - \bigcup_\alpha T_\alpha \subseteq
\Omega'\).

Their parameter (p. 108) has coordinates of sum zero, while \(\nu\) here ranges
over all of \(\mathbb C^r\). The passage is the determinant twist. Write
\(\nu = \nu' + m(\nu)(1,\dots,1)\) with \(m(\nu)\) the mean of the coordinates.
Since the coordinates of \(H(x)\) sum to \(\log\|\det x\|\), the flat family
through \(f\) satisfies \(F_\nu = \|\det\|^{m(\nu)}\,F_{\nu'}\). Since
\(\|\det \gamma\| = 1\) for rational \(\gamma\), the Eisenstein series satisfies
\(E(\nu, F_\nu)(g) = \|\det g\|^{m(\nu)}\,E(\nu', F_{\nu'})(g)\). The factor
\(\|\det g\|^{m(\nu)}\) is entire and nowhere zero in \(\nu\), and the chamber
conditions and the hyperplanes \(T_\alpha\) involve only differences of
coordinates. So the continuation and its holomorphy on \(\Omega'\) pass from
the zero-sum parameters to \(\mathbb C^r\). The Library proves this reduction
for the continuation properties in `KPEisensteinZeroSumReduction`, from the
determinant identities of `GenuineBorelDeterminantTwist`.

The trivialization of the bundle is the height twist, on functions on the whole
cover. Fix an open compact subgroup \(L\) of the finite component of the
maximal compact subgroup. Let \(V_L\) be the space of sections of level \(L\) at
\(\nu = 0\), as functions on the whole cover. Give it the Fréchet topology of
uniform convergence on compact sets of the functions and of all their right
derivatives by the Lie algebra of the archimedean component of the group. Since
\(H\) is invariant on the right under the maximal compact subgroup and smooth in
the archimedean component, \(v \mapsto \exp\langle\nu, H\rangle\, v\) is a linear
bijection of \(V_L\) onto the sections of level \(L\) at \(\nu\), with inverse
multiplication by \(\exp\langle -\nu, H\rangle\). Under these bijections the flat
families are the constant maps \(\nu \mapsto v\). Call a family
\(\nu \mapsto \varphi_\nu\) of sections of level \(L\) holomorphic near \(\nu_1\)
if \(\psi_\nu = \exp\langle-\nu, H\rangle\,\varphi_\nu\) is a holomorphic
\(V_L\)-valued map near \(\nu_1\). This identification uses the values on the
whole cover. Restriction to the maximal compact subgroup is not injective on
sections in general, because the inducing subgroup times the maximal compact
subgroup need not be the whole cover. For example, for the double cover of
\(GL_2\) over \(\mathbb Q(\sqrt{-5})\), the class of the determinant in the
ideal class group modulo squares is invariant on the left under the inducing
subgroup, trivial on the maximal compact subgroup, and takes both values. The
product of a suitable section with the indicator of the nontrivial class is a
nonzero section that vanishes on the maximal compact subgroup.

**Identification with `Eis`.** Let \(v \in V_L\) and fix \(g\). By the
hypotheses on `Eis`, \(\nu \mapsto \mathrm{Eis}(\nu, v)(g)\) is meromorphic on
\(\mathbb C^r\), holomorphic on \(U\), and equal to the series of the flat
family through \(v\) on \(D\). The continuation of Kazhdan and Patterson has
the same properties, with \(\Omega'\) in place of \(U\). Two meromorphic
functions on \(\mathbb C^r\) that agree on the open set \(D\) agree off their
polar sets (`IsMeromorphicOn.eqOn_of_eqOn_open`). Hence there is a function
\(\tilde E(\cdot, v)(g)\) holomorphic on \(\Omega'\) that equals
\(\mathrm{Eis}(\cdot, v)(g)\) on \(U \cap \Omega'\) and the convergent series
on \(D\). It is linear in \(v\). Below, \(O(W)\) is the Fréchet space of
holomorphic functions on an open set \(W\), with uniform convergence on
compact sets, and \(H^\infty(W)\) is the Banach space of bounded holomorphic
functions on \(W\) with the supremum norm.

**Step 1 (continuity on \(D\)).** For \(\nu \in D\), the linear form
\(v \mapsto \tilde E(\nu, v)(g)\) on \(V_L\) is continuous. Each partial sum of
the series over a finite set of rational elements is a finite combination of
point evaluations of \(\exp\langle\nu,H\rangle v\), so it is continuous on
\(V_L\). The series converges for every \(v\). A pointwise limit of continuous
linear forms on a Fréchet space is continuous (Banach–Steinhaus).

**Step 2 (continuity on \(\Omega'\)).** The map
\(v \mapsto \tilde E(\cdot, v)(g)\) from \(V_L\) to \(O(\Omega')\) is
continuous. Let \(K \subset \Omega'\) be compact. Since \(\Omega'\) is
connected and open, there is a connected open set \(W\) with \(K \subseteq W\),
\(\overline W\) compact in \(\Omega'\), and \(W \cap D \ne \emptyset\). For
\(c \in \mathbb N\), let \(A_c\) be the set of \(v\) with
\(|\tilde E(\nu,v)(g)| \le c\) for all \(\nu \in W\). These sets cover
\(V_L\), since each \(\tilde E(\cdot,v)(g)\) is bounded on \(\overline W\).
Each is closed. If \(v_k \in A_c\) tend to \(v\), Montel's theorem gives a
subsequence of \(\tilde E(\cdot, v_k)(g)\) converging uniformly on compact
subsets of \(W\) to a function \(G\) bounded by \(c\). By Step 1, \(G\) equals
\(\tilde E(\cdot, v)(g)\) on \(W \cap D\), hence on the connected set \(W\) by
the identity theorem, and \(v \in A_c\). Since \(V_L\) is a Fréchet space, the
Baire category theorem gives some \(A_c\) with an interior point \(v_1\). Then
\(A_c - v_1 \subseteq A_{2c}\) contains a neighborhood of \(0\). So the
seminorm \(v \mapsto \sup_K |\tilde E(\cdot,v)(g)|\) is bounded on a
neighborhood of \(0\), hence continuous.

**Step 3 (a uniform extension at \(\nu_0\)).** There are a ball \(B\) about
\(\nu_0\) and a continuous linear map \(\Psi\) from \(V_L\) to \(H^\infty(B)\)
such that \(\Psi(v) = a\,\tilde E(\cdot,v)(g)\) on
\(B - \bigcup_\alpha T_\alpha\) for every \(v\), and
\(\Psi(v)(\nu_0) = N(v)(g)\). For \(j, m \in \mathbb N\), let \(B_j\) be the ball
of radius \(1/j\) times that of \(B_0\) about \(\nu_0\). Let \(A_{j,m}\) be the
set of \(v\) for which some function \(G\) holomorphic on \(B_j\), with
\(|G| \le m\), equals \(a\,\tilde E(\cdot,v)(g)\) on
\(B_j - \bigcup_\alpha T_\alpha\). Such a \(G\) is unique, since
\(B_j - \bigcup_\alpha T_\alpha\) is dense in \(B_j\). By the hypothesis on
\(N\) and the identification above, every \(v\) has such a \(G\) on some ball,
namely the function \(H\) of the hypothesis, which agrees with
\(a\,\tilde E(\cdot,v)(g)\) on the dense set \(U \cap \Omega'\) near \(\nu_0\).
So the sets \(A_{j,m}\) cover \(V_L\), and \(G(\nu_0) = H(\nu_0) = N(v)(g)\).
Each \(A_{j,m}\) is closed. If \(v_k \in A_{j,m}\) tend to \(v\), Montel's
theorem gives a subsequence of the corresponding functions converging
uniformly on compact subsets of \(B_j\) to a function bounded by \(m\). By
Step 2 it equals \(a\,\tilde E(\cdot,v)(g)\) on
\(B_j - \bigcup_\alpha T_\alpha \subseteq \Omega'\). The Baire category theorem
gives some \(A_{j,m}\) with an interior point \(v_1\). Each \(A_{j,m}\) is
symmetric, and \(A_{j,m} + A_{j,m} \subseteq A_{j,2m}\) by linearity. So
\(A_{j,2m}\) contains a neighborhood \(V\) of \(0\). Every \(v\) is a multiple
of an element of \(V\), so every \(v\) has an extension \(\Psi(v)\) to
\(B = B_j\). By uniqueness \(\Psi\) is linear, and it is bounded by \(2m\) on
\(V\), hence continuous.

**Step 4 (equivariance).** Let \(h_f\) be the finite component of \(h\) and
\(\mathbf K_f\) the finite component of the maximal compact subgroup. Take \(L\)
inside \(\mathbf K_f \cap h_f \mathbf K_f h_f^{-1}\), inside a level of \(f'\),
and inside the conjugate by \(h_f\) of a level of \(f\). Then \(f'\),
\(R(h)f\) and the function \(\Delta_h(x) = H(xh) - H(x)\) on the whole cover
are invariant on the right under \(L\). Let
\[
  \psi_\nu = \exp\langle\nu, \Delta_h\rangle\,R(h)f ,
  \qquad\text{so that}\qquad
  \exp\langle\nu, H\rangle\,\psi_\nu = R(h)F_\nu .
\]
Since \(H(bx) = H(b) + H(x)\) for \(b\) in the Borel subgroup, \(\Delta_h\) is
invariant on the left under the inducing subgroup, so each term
\(\exp\langle\nu_0,\Delta_h\rangle\,\langle\nu-\nu_0,\Delta_h\rangle^k\,
(R(h)f)/k!\) of the expansion of \(\psi_\nu\) in powers of \(\nu-\nu_0\) lies in
\(V_L\). Since \(\Delta_h\) is smooth in the archimedean component, the series
converges in \(V_L\), uniformly for \(\nu\) in compact sets, because each
seminorm involves finitely many derivatives on one compact set. So
\(\nu \mapsto \psi_\nu\) is an entire \(V_L\)-valued map, and
\(\psi_{\nu_0} = \exp\langle-\nu_0,H\rangle\,R(h)F_{\nu_0} =
\exp\langle-\nu_0,H\rangle\,F'_{\nu_0} = f'\).

A continuous linear map sends holomorphic vector-valued maps to holomorphic
ones. So by Step 2, \((\nu_1, \nu_2) \mapsto \tilde E(\nu_1, \psi_{\nu_2})(g)\)
is holomorphic in each variable on \(\Omega' \times \mathbb C^r\), and
continuous. By Osgood's lemma it is jointly holomorphic, and its restriction
\(\nu \mapsto \tilde E(\nu,\psi_\nu)(g)\) to the diagonal is holomorphic on
\(\Omega'\). On \(D\) the series gives
\[
  \tilde E(\nu, \psi_\nu)(g) = \sum_\gamma (R(h)F_\nu)(\gamma g)
    = \sum_\gamma F_\nu(\gamma g h) = \tilde E(\nu, f)(gh) .
\]
Here \(\nu \mapsto \tilde E(\nu, f)(gh)\) is the function of the identification
for a level of \(f\), holomorphic on \(\Omega'\). By the identity theorem the
two sides agree on \(\Omega'\). By Step 3 and the same argument with \(\Psi\),
\(\nu \mapsto \Psi(\psi_\nu)(\nu)\) is holomorphic on \(B\), and on
\(B - \bigcup_\alpha T_\alpha\) it equals
\(a(\nu)\,\tilde E(\nu,\psi_\nu)(g) = a(\nu)\,\tilde E(\nu,f)(gh)\). By the
hypothesis on \(N\) for \(f\) at the point \(gh\),
\(a(\nu)\,\tilde E(\nu,f)(gh)\) also agrees near \(\nu_0\), on the dense set
\(U \cap \Omega'\), with a function holomorphic at \(\nu_0\) whose value there
is \(N(f)(gh)\). Two holomorphic functions on a ball that agree on a dense set
are equal, so
\[
  N(f)(gh) = \Psi(\psi_{\nu_0})(\nu_0) = \Psi(f')(\nu_0) = N(f')(g) .
\]
Since \(g\) is arbitrary, \(N(f') = R(h)\,N(f)\).

The statement holds for every \(\nu_0\) in the open positive chamber and every
\(a\). The chamber condition is what makes the Baire argument start: it puts a
punctured neighborhood of \(\nu_0\), with the hyperplanes \(T_\alpha\)
removed, in one connected region of holomorphy together with \(D\).

## The residues at the exceptional points

`IsKPExceptionalResidue.rightTranslation_eq_of_limitEquivariance` applies the
statement at \(\nu_0 = 0\). Suppose that:

- \(\omega\) is exceptional (`IsKPAdelicExceptionalCharacter`), so that
  \(n(\lambda_i - \lambda_j) = j - i > 0\) for \(i < j\)
  (`IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`); hence \(\nu_0 = 0\)
  lies in the open positive chamber;
- each \(\Lambda_{ij}\) is meromorphic on \(\mathbb C\);
- \(C\) is holomorphic at \(0\) and agrees near \(0\) with
  \(\bigl(\prod_{i<j}\Lambda_{ij}(n(\nu_i-\nu_j))\bigr)^{-1}\) wherever every
  factor is holomorphic (for an exceptional \(\omega\), such a \(C\) is given
  by `IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor`);
- for every \(f\) and \(g\), \(C(\nu)\,\mathrm{Eis}(\nu,f)(g)\) agrees on \(U\)
  near \(0\) with a function holomorphic at \(0\).

Then every residue \(\theta\) in the sense of `IsKPExceptionalResidue`
satisfies \(\theta(R(h)f) = R(h)\,\theta(f)\) whenever \(f\) and \(R(h)f\) are
sections. The proof takes \(a = C\), \(N = \theta\), and the flat families
through \(f\) and \(R(h)f\) (`flatBorelFamily`). The value of the second
family at \(0\) is \(R(h)f\). By
`IsKPExceptionalResidue.eq_of_eventually_eq` (in `KPExceptionalResidueLimit`),
\(\theta(f)(g)\) is the value at \(0\) of the holomorphic extension of
\(C\cdot\mathrm{Eis}(\cdot,f)(g)\).
