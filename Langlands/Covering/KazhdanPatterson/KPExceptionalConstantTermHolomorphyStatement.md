# Holomorphy of the normalized constant term at an exceptional point

This module states that, at an exceptional quasicharacter of the cover of
\(GL_r(\mathbb A_K)\) of Kazhdan and Patterson (*Metaplectic forms*, Publ.
Math. IHÉS 59 (1984), §II.1), the constant term along the Borel subgroup of the
continued Eisenstein series becomes holomorphic at the exceptional point once it
is multiplied by the normalizing factor \(\prod_{i<j}\Lambda_{ij}^{-1}\) of the
residue. The module states this and does not prove it.

## Setting

The binders are those of `KPExceptionalResidueProperties` in
`KPExceptionalResidueStatement`:

- the cover given by `D`, with the lift `σ` of \(GL_r(K)\);
- an exceptional genuine quasicharacter \(\omega\)
  (`IsKPAdelicExceptionalCharacter`) with real exponent \(\lambda\);
- its root characters \(\chi_{ij}\) (`IsKPRootPowerHeckeCharacter`) and their
  completed L-functions \(\Lambda_{ij}\) (`HeckeCharacter.IsCompletedLFunction`);
- the space \(\mathcal F_0(\omega)\) of sections (`kpEisensteinSections`);
- a function `Eis ν f` and an open set \(U\) satisfying the two defining
  properties of the continued Eisenstein series. Where
  \(\lambda + \operatorname{Re}\nu - \rho\) lies in the open dominant chamber,
  that is, \(\lambda_i + \operatorname{Re}\nu_i - \lambda_{i+1} -
  \operatorname{Re}\nu_{i+1} > 1\) for every adjacent pair
  (`IsKPEisensteinDominant`), `Eis ν f` is the Eisenstein series of the flat
  family through \(f\). For every \(f\) and \(g\), \(\nu \mapsto\) `Eis ν f g`
  is meromorphic on \(\mathbb C^r\) and holomorphic on the common open dense
  set \(U\).

The constant term is `borelConstantTerm`, the iterated average over the lifted
unipotent radicals of `kpNumberFieldUnipotentLiftFamily`. This is the constant
term used in `KPEisensteinConstantTermStatement`.

## The statement

`KPExceptionalConstantTermHolomorphyProperties D c hOpen hπ hA σ hσ ε` asserts
the following. Let \(C\) be holomorphic at \(0\) with
\[
  C(\nu) = \Bigl(\prod_{i<j}\Lambda_{ij}\bigl(n(\nu_i-\nu_j)\bigr)\Bigr)^{-1}
\]
for all \(\nu\) near \(0\) at which every \(\Lambda_{ij}\) is holomorphic at
\(n(\nu_i-\nu_j)\). Such a \(C\) exists because each
\(1/\Lambda_{ij}\) extends holomorphically to a neighbourhood of \(0\) (see
step 6 below). It is unique near \(0\), since these points are dense. Then for every \(f \in \mathcal F_0(\omega)\) there is a
neighbourhood \(W\) of \(0\) such that, for every \(g\), there is a function
\(H\) holomorphic on \(W\) with
\[
  C(\nu)\,\bigl(\text{constant term of } \mathrm{Eis}(\nu, f)\bigr)(g) = H(\nu)
  \qquad (\nu \in W \cap U).
\]
The neighbourhood depends on \(f\) but not on \(g\).

`KPExceptionalConstantTermHolomorphyStatement` asserts these properties for the
number field cover built from the Hilbert symbol
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with its rational
splitting (`WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`), and for every
injective character \(\varepsilon\) of \(\mu_n(K)\). The binders are those of
`KPExceptionalResidueStatement`, together with compactness of
\(\mathbb A_K/K\), which the definition of `borelConstantTerm` requires.

## Why it is expected to hold

The statement is derived. On p. 114 Kazhdan and Patterson compute the constant
term of the residue \(\theta(g, f_0)\) from Proposition II.1.2: it equals
\(T_{w_0}(f_0,\omega)(g)\) for the longest Weyl group element \(w_0\), where
\[
  T_{w_0}(f_0,\omega) = \lim_{\omega' \to \omega}
    \Bigl(\prod_{\alpha>0} L\bigl((\omega')_\alpha^n\bigr)^{-1}\Bigr)
    I_{w_0}(f_0,\omega').
\]
Their second display expresses this limit through the function \(f_*\)
corresponding to \(f_0\) (p. 109, recalled below), for a tensor
\(f_* = \bigotimes_v f_{*,v}\), as
\[
  Z_K(2)^{-(r-1)}\, Z_K(3)^{-(r-2)} \cdots Z_K(r)^{-1}
  \bigotimes_v I''_{w_0,v}(f_{*,v}),
  \qquad Z_K(s) = L(\|\cdot\|^s),
\]
with the local operators \(I''_{w,v}\) of p. 112. These include the local
\(\varepsilon\)-factors. Comparing the first two displays of p. 112 with the
global functional equation shows that an exact identity in terms of the
\(I''_{w_0,v}\) also needs the inverse of the product of the global
\(\varepsilon\)-factors \(\varepsilon(\omega_\alpha^n)\), which the display
omits. With the local operators normalized only by the Euler ratios
\(L_v(\|\cdot\|\omega_\alpha^n)\,L_v(\omega_\alpha^n)^{-1}\), as in the last
display of p. 110, the identity is exact with the scalar
\(\prod_{i<j} Z_K(1+j-i)^{-1} = Z_K(2)^{-(r-1)} \cdots Z_K(r)^{-1}\). Only
holomorphy is used below, and these nonzero constants do not affect it.

Kazhdan and Patterson do not state the holomorphy of the other normalized
terms. The argument below derives it for every Weyl group element \(w\)
separately, from the formulas on pp. 109–111 and the local results of
Chapter I. For \(w \ne w_0\) some simple root \(\alpha\) has \(w\alpha > 0\).
Its reciprocal completed factor \(\Lambda_\alpha(n\nu_\alpha)^{-1}\) then occurs
in the normalized term and vanishes at \(0\). This is why only \(w_0\)
contributes on p. 114.

**The case \(r = 0\).** The Lean statement allows \(r = 0\). Then the parameter
space \(\mathbb C^0\) is a single point, so \(W = \{0\}\) is a neighbourhood of
\(0\). For each \(g\) the function
\(H(\nu) = C(\nu)\,(\text{constant term of } \mathrm{Eis}(\nu,f))(g)\) is
holomorphic on it, since every function on a point is. The steps below
assume \(r \ge 1\), where the mean of the coordinates and the first coordinate
used in Step 1 make sense.

**The two realizations.** The section \(f\) of the Lean statement is a function
\(f_0\) in \(\mathcal F_0(\omega)\) (p. 108). It is left equivariant under the
rational torus, the \(n\)-th powers and the center, and its flat family is
written \(f_{0,\nu}\). Kazhdan and Patterson (p. 109) also use the space
\(\mathcal F_*(\omega_*)\) of functions \(f_*\) that are left equivariant under
\(\tilde H_{*,\mathbb A} N_{\mathbb A}\), where \(\tilde H_*\) is a maximal
abelian subgroup of the torus of the cover. The inverse isomorphisms are
\[
  f_*(g) = \int_{\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\backslash
     \tilde H_{*,\mathbb A}} (\omega_*\mu_{\mathbb A})(h)^{-1} f_0(hg)\,dh,
  \qquad
  f_0(g) = \sum_{h \in H^*_{n,k} Z^*_k \backslash H^*_k} f_*(hg).
\]
They commute with right translations, so they preserve the level. With the
choice \((\omega_s\omega)_* = \omega_s\omega_*\) of p. 109 they carry flat
families to flat families: \(f_{0,\nu}\) corresponds to \(f_{*,\nu}\).

1. *Continuation and the constant term.* Kazhdan and Patterson continue \(E\) as
   a meromorphic function on \(\Omega \times \mathcal F_0(\Omega)\) with values
   in the slowly increasing functions on \(G^*_k\backslash\tilde G_{\mathbb A}\)
   (p. 109; Theorem II.1.3, p. 111). Their parameter space \(\Omega\) is the
   space of the zero-sum parameters: the exponents \(s\) lie in the span of the
   roots, so \(\sum_i \nu_i = 0\) (pp. 39, 108). Near any zero-sum point,
   \(E(\nu', f_{0,\nu'}) = d(\nu')^{-1}F(\nu')\), where \(d \not\equiv 0\) is a
   scalar holomorphic function and \(F\) is holomorphic with values in
   continuous functions. These carry the topology of uniform convergence on
   compact sets.

   *Extension to all parameters.* Write \(\nu = \nu' + m(\nu)(1,\dots,1)\),
   where \(m(\nu) = r^{-1}\sum_i \nu_i\) is the mean and \(\nu'\) is the
   zero-sum projection. The flat family satisfies
   \(f_{0,\nu}(g) = \|\det g\|^{m(\nu)} f_{0,\nu'}(g)\), where \(\|\det g\|\) is
   the adelic absolute value of the determinant of the image of \(g\) in
   \(\mathrm{GL}_r(\mathbb A)\). It is trivial on rational points, by the
   product formula, and on the unipotent radical. So in the range of
   convergence
   \(E(\nu, f_{0,\nu})(g) = \|\det g\|^{m(\nu)}E(\nu', f_{0,\nu'})(g)\), and
   this formula defines the continuation to all of \(\mathbb C^r\). Near any
   point it is \(d(\nu')^{-1}\) times the holomorphic function-valued
   \(\|\det\cdot\|^{m(\nu)}F(\nu')\), where \(d(\nu')\) is not identically
   zero as a function of \(\nu\). The Library's module
   `Langlands.Covering.KazhdanPatterson.KPEisensteinZeroSumReduction`
   (`kpEisensteinContinuationProperties_of_zeroSum`) performs the same
   transport for the continuation properties.

   The constant term `borelConstantTerm` averages over the compact quotient of
   the lifted unipotent radical, and so is continuous and linear for the
   topology of uniform convergence on compact sets. Hence
   \(\nu \mapsto (\text{constant term of } E(\nu,f_{0,\nu}))(g)\) is
   meromorphic on \(\mathbb C^r\). The twist \(\|\det(ug)\|^{m(\nu)} =
   \|\det g\|^{m(\nu)}\) does not depend on the unipotent integration variable
   \(u\), and likewise in the integrals defining \(I^0_w\). Let \(T\) be the
   open positive chamber, the set of \(\nu\) with
   \(\lambda_i - \lambda_j + \operatorname{Re}(\nu_i - \nu_j) > 0\) for all
   \(i < j\). It is a tube over an open convex cone, hence connected. It
   contains the range of absolute convergence and, at an exceptional point,
   the polydisc \(P\) about \(0\) of step 4. By steps 3 to 5 and 7, each
   \(\nu \mapsto (I^0_w f_{0,\nu})(g)\) is meromorphic on \(T\). So the identity
   \(\text{constant term} = \sum_w (I^0_w f_{0,\nu})(g)\) of Proposition II.1.2
   (p. 110), valid in the range of absolute convergence, holds on \(T\) as an
   identity of meromorphic functions. Two scalar
   meromorphic functions that agree on a nonempty open set agree wherever both
   are holomorphic, by the identity theorem
   (`Langlands.Analysis.Meromorphic.IsMeromorphicOn.eqOn_of_eqOn_open`).

   *Identification with `Eis`.* Let \(U_E\) be the open dense set on which
   \(E(\cdot, f_{0,\cdot})\) is holomorphic with values in functions. For each
   point \(x\) of the cover, `Eis ν f x` and \(E(\nu,f_{0,\nu})(x)\) are
   meromorphic on \(\mathbb C^r\) and agree on the nonempty open range of
   convergence. By the same identity theorem they agree on \(U \cap U_E\).
   Moreover \(U \subseteq U_E\). Let \(\nu_1 \in U\). Take a polydisc
   \(P \subseteq U\) about \(\nu_1\), in coordinates in which the denominator
   \(d(\nu')\) is regular in the first variable, so small that it has no zero
   on
   \(\{|\zeta_1 - \nu_{1,1}| = \rho\} \times \overline{P'}\). On this compact set,
   \(E\) is holomorphic with values in functions and agrees with `Eis`. For
   \(\nu\) in a smaller polydisc, Cauchy's formula in the first variable writes
   `Eis ν f` as the integral of \(E(\zeta_1,\nu')/(\zeta_1-\nu_1)\) over that
   circle, for every \(x\) at once. This integral is holomorphic in \(\nu\) with
   values in functions. So \(E\) extends holomorphically to a neighbourhood of
   \(\nu_1\), that is, \(\nu_1 \in U_E\). Consequently, on \(U\) the constant term
   of `Eis ν f` at \(g\) is holomorphic, and on \(U \cap T\) it equals
   \(\sum_w (I^0_w f_{0,\nu})(g)\) as a meromorphic function.

2. *The Weyl terms in the two realizations.* By Proposition II.1.2, \(I^*_w\) is
   the map that corresponds to \(I^0_w\) under the isomorphisms, for the
   characters \(\omega_s\omega\) and \(w(\omega_s\omega)\). Hence
   \[
     (I^0_w f_{0,\nu})(g) = \sum_{h \in H^*_{n,k} Z^*_k \backslash H^*_k}
        (I^*_w f_{*,\nu})(hg). \tag{\(*\)}
   \]
   The computation of steps 3 to 6 concerns \(I^*_w f_{*,\nu}\). Step 7
   returns to \(f_0\) through \((*)\).

3. *Factorization outside a finite set of places.* Let \(S\) be a finite set of
   places containing the archimedean places, the places with \(|n|_v < 1\), and
   the finite places at which \(f_0\), hence \(f_*\), is not right invariant
   under the splitting \(K^*_v\) of the maximal compact subgroup. Elements of
   the cover supported at disjoint sets of places commute, since the cocycle is
   the product of the local cocycles. Let \(v \notin S\), and let \(y\) be
   supported away from \(v\). Write \(x_v = tuk\) with \(t\) in the covered
   torus, \(u\) unipotent and \(k \in K^*_v\). Then
   \(f_*(y x_v) = f_*(tuy)\). This vanishes if \(t \notin \tilde H_{*,v}\), by
   the argument in the proof of Lemma I.1.3 (p. 60), which uses only the left
   equivariance at \(v\) and the right invariance under the torus of
   \(K^*_v\). Otherwise it equals \((\omega_{*,v}\delta_v^{1/2})(t)\,f_*(y)\). So
   \(f_*(y x_v) = f_*(y)\,v_0(x_v)\), where \(v_0\) is the
   \(K^*_v\)-invariant vector of the local induced space with value \(1\) at
   \(1\). Since \(x_v \in K^*_v\) for almost all \(v\), peeling off the finitely
   many remaining places outside \(S\) gives
   \[
     f_*(x) = f_{*,S}(x_S)\prod_{v \notin S} v_0(x_v),
     \qquad f_{*,S}(x_S) = f_*(x_S),
   \]
   where \(x_S\) is the component of \(x\) at \(S\). The function \(f_{*,S}\) on
   the cover of \(G(F_S) = \prod_{v\in S} G(F_v)\) is continuous, smooth jointly
   in all archimedean places, invariant under an open subgroup at the finite
   places of \(S\), and left equivariant under \(\tilde H_{*,S}N_S\). It is not
   decomposed further: a jointly smooth function need not be a finite sum of
   tensor products over the places of \(S\). Since
   \(\exp\langle\nu,H(x)\rangle = \prod_v \exp\langle\nu,H_v(x_v)\rangle\), the
   flat family is \(f_{*,\nu}(x) = f_{*,S,\nu}(x_S)\prod_{v\notin S}
   v_0(\omega'_v)(x_v)\), with \(\omega' = \omega_s\omega\).

   The convention for the Weyl terms is that of Proposition II.1.2 (p. 110)
   and of the Library's `borelIntertwiningIntegrand` in
   `GenuineBorelConstantTerm`. The group \(N_w = N \cap wN^-w^{-1}\) consists
   of the upper unipotent matrices whose root spaces are the positive roots
   \(\beta\) with \(w^{-1}\beta < 0\), where \(N^-\) is the lower unipotent
   group and \(w\) also denotes its permutation matrix. The integrand of
   \(I_w f\) at \(x\) is \(f(\tilde w^{-1} u x)\), with \(\tilde w\) the rational
   lift of \(w\). The roots \(\beta\) of \(N_w\) correspond to the positive
   roots \(\alpha = -w^{-1}\beta\) with \(w\alpha < 0\), and these index the
   factors below. Since components at disjoint sets of places commute,
   \(\tilde w^{-1}\) is the product of a component \(\tilde w_S^{-1}\) at \(S\)
   and local components outside \(S\), chosen as in Proposition II.1.2. In the
   range of absolute convergence, Fubini's theorem over
   \(N_w(\mathbb A) = N_w(F_S) \times \prod'_{v\notin S} N_w(F_v)\), as in the
   factorization of Proposition II.1.2 with the places of \(S\) grouped
   together, gives
   \[
     (I^*_w f_{*,\nu})(x) = J_{w,S}(\nu)(x_S)
       \prod_{v\notin S} (I_{w,v}\, v_0(\omega'_v))(x_v),
     \qquad
     J_{w,S}(\nu)(x_S) = \int_{N_w(F_S)} f_{*,S,\nu}(\tilde w_S^{-1} u x_S)\,du .
   \]
   For \(v \notin S\), Proposition I.2.4 (p. 63) gives
   \[
     I_{w,v}\, v_0(\omega'_v) = \prod_{\alpha>0,\,w\alpha<0}
       m_v\,\frac{L_v(\chi_\alpha, n\nu_\alpha)}{L_v(\chi_\alpha, 1+n\nu_\alpha)}
     \; v_0(w\omega'_v),
   \]
   with \(\nu_\alpha = \nu_i - \nu_j\) for \(\alpha = (i,j)\) and \(m_v\) the
   measure of the local integers, equal to \(1\) at almost all \(v\). So the
   term of \(w\) at a point \(x\) is a nonzero constant times the product of
   three kinds of factors: the partial Euler products
   \(L^S(\chi_\alpha, n\nu_\alpha)/L^S(\chi_\alpha, 1+n\nu_\alpha)\) for
   \(\alpha > 0\) with \(w\alpha < 0\); the joint integral
   \(J_{w,S}(\nu)(x_S)\); and the values \(v_0(w\omega'_v)(x_v)\) of the
   spherical output vectors. By steps 4 and 5 this product is meromorphic on
   \(T\), and it continues the left side there.

4. *The joint integral at \(S\).* First a bound in the compact picture. Every
   \(y\) in the cover of \(G(F_S)\) is \(t'\,t_j\,u\,k\), with
   \(t' \in \tilde H_{*,S}\), \(u\) unipotent, \(k\) in the maximal compact
   subgroup \(\mathbf K_S\), and \(t_j\) in a finite set of representatives of
   the covered torus modulo \(\tilde H_{*,S}\). The set is finite because
   \(H_{*,v}\) contains the \(n\)-th powers and \(H_v/H_v^n\) is finite at
   every place. Left equivariance gives
   \(f_{*,S}(y) = (\omega_*\delta^{1/2})(t')\,f_{*,S}(t_j k)\), and
   \(|(\omega_*\delta^{1/2})(t')| = e^{\langle\lambda+\rho,H(t')\rangle}\). With
   \(H(y) = H(t') + H(t_j)\) this gives
   \[
     |f_{*,S,\nu}(y)| \le M\,\Phi_{\lambda+\operatorname{Re}\nu}(y),
     \qquad \Phi_\mu(y) = e^{\langle\mu+\rho,H(y)\rangle}
       = \prod_{v\in S}\Phi_{\mu,v}(y_v),
   \]
   where \(M = \max_j \sup_{k\in\mathbf K_S}|f_{*,S}(t_jk)|\,
   e^{-\langle\lambda+\rho,H(t_j)\rangle}\) is finite by continuity and
   compactness. For fixed \(x_S\), \(H(y x_S) - H(y) = H(\kappa(y)x_S)\), with
   \(\kappa(y) \in \mathbf K_S\), is bounded. Since \(\Phi_\mu\) depends only on
   the image in \(G(F_S)\), where \(\tilde w_S^{-1}\) maps to the permutation
   matrix \(w^{-1}\), we get
   \(\Phi_\mu(\tilde w_S^{-1} u x_S) \le c\,\Phi_\mu(w^{-1}u)\) with \(c\) uniform
   for \(\mu\) in a bounded set. As \(w \in \mathbf K_S\) and \(\Phi_\mu\) is right
   invariant under \(\mathbf K_S\), \(\Phi_\mu(w^{-1}u) = \Phi_\mu(w^{-1}uw)\), and
   \(u \mapsto w^{-1}uw\) maps \(N_w\) onto the lower unipotent group
   \(N^- \cap w^{-1}Nw\), whose roots are the \(-\alpha\) with \(\alpha > 0\) and
   \(w\alpha < 0\). So
   \[
     \int_{N_w(F_S)}\Phi_\mu(w^{-1}u)\,du
       = \prod_{v\in S}\int_{(N^-\cap w^{-1}Nw)(F_v)}\Phi_{\mu,v}(\bar u_v)\,
         d\bar u_v .
   \]
   Each local factor is the integral of the absolute value of a section of a
   local principal series with real exponent \(\mu\), along the intertwining
   integral for \(w\) in the convention above. It is finite when
   \(\mu_i - \mu_j > 0\) for every \(\alpha = (i,j) > 0\) with \(w\alpha < 0\).
   This is the local absolute convergence of Propositions I.2.3 (pp. 62–65)
   and I.6.1 (p. 102), which is the classical (Gindikin–Karpelevich)
   convergence for the linear group.

   Uniformity near \(0\). At an exceptional point
   \(n(\lambda_i - \lambda_j) = j - i \ge 1\) for \(i < j\), because the
   simple-root characters have absolute value \(\|\cdot\|\). Let \(P\) be the
   polydisc \(|\nu_i| < 1/(4n)\). For \(\nu \in P\), \(\mu = \lambda +
   \operatorname{Re}\nu\) lies in the box
   \(Q = \lambda + [-1/(4n), 1/(4n)]^r\), on which \(\mu_i - \mu_j \ge
   1/(2n) > 0\) for \(i < j\). The function \(\mu \mapsto \Phi_\mu(y)\) is the
   exponential of a linear function of \(\mu\), hence convex. So on \(Q\) it is
   at most the sum of its values at the \(2^r\) vertices \(\mu_k\) of \(Q\).
   Hence for \(\nu \in P\) the integrand of \(J_{w,S}(\nu)(x_S)\) is bounded by
   \(M c \sum_k \Phi_{\mu_k}(w^{-1}u)\). This function is integrable and does not
   depend on \(\nu\). The integrand is entire in \(\nu\) for each \(u\). By
   dominated convergence and Morera's theorem in each variable, together with
   Osgood's lemma, \(J_{w,S}(\cdot)(x_S)\) is holomorphic on \(P\), for every
   \(x_S\). The polydisc \(P\) depends only on \(n\), not on \(x\) or \(f\).
   The same argument on compact subsets of \(T\) shows that
   \(J_{w,S}(\cdot)(x_S)\) is holomorphic on \(T\).

5. *Spherical outputs.* Fix \(x\). For all but finitely many \(v \notin S\) the
   component \(x_v\) lies in \(K^*_v\), where \(v_0(w\omega'_v)(x_v) = 1\) does
   not depend on \(\nu\). At each of the finitely many remaining places, the
   Iwasawa decomposition of \(x_v\) writes \(v_0(w\omega'_v)(x_v)\) as a fixed
   constant times an exponential in \(\nu\), which is entire. So the product
   of the spherical output values is a finite product of entire functions of
   \(\nu\).

6. *The normalized terms on the \(f_*\) side.* After multiplication by \(C\),
   the term of \(w\) at \(x\) is a nonzero constant times the product of
   - \(\Lambda_\alpha(n\nu_\alpha)^{-1}\) for \(\alpha > 0\) with
     \(w\alpha > 0\), holomorphic near \(0\): for a simple root
     \(\chi_\alpha = \|\cdot\|\) and \(\Lambda_\alpha\) has a pole at
     \(0\), and otherwise \(|\chi_\alpha| = \|\cdot\|^{j-i}\) with
     \(j - i \ge 2\) puts \(0\) in the half-plane of absolute convergence,
     where \(\Lambda_\alpha\) has no zero;
   - the partial \(L^S(\chi_\alpha, 1+n\nu_\alpha)^{-1}\) for
     \(w\alpha < 0\), holomorphic near \(0\) because
     \(|\chi_\alpha| = \|\cdot\|^{j-i}\) puts \(1 + n\nu_\alpha\) in the
     half-plane of absolute convergence;
   - the inverses of the local factors at the places of \(S\), which are
     entire;
   - the joint integral \(J_{w,S}(\nu)(x_S)\) of step 4, holomorphic on
     \(P\);
   - the entire spherical output values of step 5.

   Let \(W \subseteq P\) be a neighbourhood of \(0\) on which the scalar
   factors are holomorphic. The polydisc \(P\) of step 4 depends only on
   \(n\), the scalar factors do not involve \(x\), and the entire factors of
   step 5 impose no condition. So one neighbourhood \(W\) serves for all
   \(x\): \(C(\nu)(I^*_w f_{*,\nu})(x)\) is holomorphic on \(W\) for every
   \(x\). The estimate of step 4 handles the component at \(S\) jointly, so no
   decomposition of the section into tensor products over the places of \(S\)
   is needed.

7. *Back to \(f_0\).* Fix \(g\). Only finitely many terms of \((*)\) are nonzero,
   and which ones does not depend on \(\nu\). Let \(S_g\) consist of \(S\) and
   the places where \(g_v \notin K^*_v\). For \(v \notin S_g\), the factor
   at \(v\) of \(I^*_w f_{*,\nu}\) in step 3 is a multiple of
   \(v_0(w\omega'_v)\). A \(K^*_v\)-invariant vector vanishes on the torus
   outside \(\tilde H_{*,v}\), by the proof of Lemma I.1.3 (p. 60): it is
   determined by its values at representatives of
   \(\tilde H_{*,v}\backslash\tilde H_v\), and it vanishes at those outside
   \(\tilde H_{*,v}\) by the maximality of \(\tilde H_{*,v}\). So
   \((I^*_w f_{*,\nu})(hg) = 0\) for every \(\nu\) unless
   \(h_v \in \tilde H_{*,v}\) for all \(v \notin S_g\). These rational \(h\) form
   a subgroup \(X\) of \(H_k\), and the set of contributing classes is contained
   in the image of \(X\) in \(H^*_{n,k}Z^*_k\backslash H^*_k\). This image is
   finite. Here \(Z_{\mathbb A}\) denotes the scalars that are central in the
   cover at every place: by Proposition 0.1.1 (p. 42), a scalar \(a\) is
   central at \(v\) exactly when \(a^{m} \in K_v^{\times n}\), where
   \(m = r-1+2rc\). Write \(\mathfrak K\) for the kernel of
   \(K^\times/K^{\times n} \to \prod_v K_v^\times/K_v^{\times n}\), which is
   finite (of order at most \(2\)) by the Grunwald–Wang theorem. Consider the
   chain
   \[
     X \supseteq H_k \cap H_{*,\mathbb A} \supseteq
     \Gamma := H_k \cap H_{n,\mathbb A}Z_{\mathbb A} \supseteq \Gamma_0 .
   \]
   - \(X/(H_k \cap H_{*,\mathbb A})\) embeds in the finite group
     \(\prod_{v \in S_g} H_v/H_{*,v}\), since \(H_{*,v}\) contains the
     \(n\)-th powers.
   - \((H_k \cap H_{*,\mathbb A})/\Gamma\) embeds in the finite group
     \(((H_kH_{n,\mathbb A}Z_{\mathbb A}) \cap H_{*,\mathbb A})/
     H_{n,\mathbb A}Z_{\mathbb A}\) (pp. 108–109). The inclusion
     \(\Gamma \subseteq H_{*,\mathbb A}\) holds because \(\tilde H_*\) is a
     maximal abelian subgroup and so contains the center \(\tilde H_n\tilde Z\)
     of the covered torus.
   - Let \(h = \operatorname{diag}(h_1,\dots,h_r) \in \Gamma\). At each place
     \(h = a_v\operatorname{diag}(t_{v,1}^n,\dots,t_{v,r}^n)\) with
     \(a_v^{m} \in K_v^{\times n}\). Hence every ratio \(h_i/h_1\) is an
     \(n\)-th power at every place, and so is
     \(h_1^{m} = a_v^{m}t_{v,1}^{nm}\). The map
     \(\varphi(h) = (h_1^{m}, h_2/h_1, \dots, h_r/h_1)\), taken modulo
     \(K^{\times n}\), is a homomorphism \(\Gamma \to \mathfrak K^r\). Let
     \(\Gamma_0\) be its kernel, of index at most \(|\mathfrak K|^r\) in
     \(\Gamma\).
   - Every \(h \in \Gamma_0\) is a product
     \(h = a\cdot\operatorname{diag}(1, s_2^n, \dots, s_r^n)\) with
     \(s_i \in K^\times\), where the scalar \(a = h_1\) satisfies
     \(a^{m} \in K^{\times n}\). Such a scalar is central at every place, so it
     lies in \(Z^*_k\). This holds whether \(Z^*_k\) is read as the rational
     scalars that are central at every place or as all rational scalars. So
     \(\Gamma_0 \subseteq H^*_{n,k}Z^*_k\).

   Therefore the contributing classes number at most
   \(\prod_{v \in S_g}|H_v/H_{*,v}|\) times the order of the finite group of
   pp. 108–109 times \(|\mathfrak K|^r\). This bound depends on \(g\) through
   \(S_g\), but the set of contributing classes does not depend on \(\nu\).

   Hence, by step 6, \(C(\nu)(I^0_w f_{0,\nu})(g)\) is a finite sum of
   functions holomorphic on \(W\). Its holomorphic extension to \(W\) is
   denoted \(H_w\).

8. *Conclusion.* Let \(H = \sum_w H_w\), holomorphic on \(W\). By step 1, for
   \(\nu \in W \cap U\) the function
   \(C(\nu)\,(\text{constant term of } \mathrm{Eis}(\nu,f))(g)\) is holomorphic
   and agrees with \(H(\nu)\) as a meromorphic function. Two holomorphic
   functions that agree on a dense open subset of \(W \cap U\) agree on all of
   it. So \(C(\nu)\,(\text{constant term of } \mathrm{Eis}(\nu,f))(g) = H(\nu)\)
   on \(W \cap U\), with \(W\) independent of \(g\).
