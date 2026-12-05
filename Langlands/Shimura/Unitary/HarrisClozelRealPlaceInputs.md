# The real-place inputs of Clozel's stable descent

At a real place of the totally real field, Clozel's comparison of the twisted trace formula
of \(\mathrm{GL}_n\) over the CM field with the stable trace formula of the unitary group
(Clozel 1991, §4) uses a pair of archimedean test functions. One is a function \(\varphi\) on
\(\mathrm{GL}_n(\mathbb C)\), twisted by \(\theta(x)=\sigma(x)^{-1}\), and the other is a function
\(f\) on the real unitary group \(U\) of the involution \(\sigma\). The module
`Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` states the properties of such a pair
that the descent uses, in two cases: a place where \(U=U(n-1,1)\) (`NoncompactPlacePair`) and
a place where \(U=U(n)\) is compact (`CompactPlacePair`). `HarrisClozelRealPlaceInputs` asserts
both in every rank \(n\).

The file states these properties and does not prove them. They are the archimedean harmonic
analysis that Clozel quotes or proves in §3, from twisted Euler–Poincaré functions,
discrete-series pseudo-coefficients and Shelstad's and Bouaziz's transfer. Each statement
records what the descent consumes, which is often weaker than the source. Those weakenings
are listed at the end.

## The model

The model is the one-factor matrix algebra of the Harris charts. `MatrixAlgebra n` is
`Unit → Matrix (Fin n) (Fin n) ℂ`, and `ComplexGroup n` is its group of units
\(\mathrm{GL}_n(\mathbb C)\), with the topology of the units. `matrixOf g` is the matrix of a
point.

- `noncompactInvolution n` is `harrisArchimedeanInvolution n Unit ()`, the involution
  \(X\mapsto JX^*J\) with \(J=\mathrm{diag}(1,\dots,1,-1)\). Its unitary group is
  \(U(n-1,1)\). Its maximal compact subgroup is `harrisUnitaryK n Unit ()`, the block
  diagonal group \(U(n-1)\times U(1)\), and its Harish-Chandra pair is
  `harrisUnitaryPair n Unit ()`.
- `compactInvolution n` is `AlgebraInvolution.pi fun _ => signatureAdjoint n n`, the
  involution \(X\mapsto X^*\). Its unitary group is \(U(n)\).

For an involution \(\sigma\), the twist is \(\theta=\) `σ.inverseUnits`, \(\theta(x)=\sigma(x)^{-1}\).
The real unitary group `σ.unitary` is the group of \(\theta\)-fixed units, and the norm is
`σ.twistedNorm δ` \(=\delta\,\theta(\delta)\).

- `IsRegular g`: the characteristic polynomial of `matrixOf g` is separable, so \(g\) is
  regular semisimple.
- `IsElliptic g`: every eigenvalue of `matrixOf g` has absolute value \(1\).

The centralizer of a regular semisimple point of \(U(n-1,1)\) is a maximal torus. It is
compact exactly when all eigenvalues lie on the unit circle: on a torus with a split factor,
the eigenvalue pair \((z,\bar z^{-1})\) of that factor coincides when \(|z|=1\), and the point is
then not regular.

### Measurable structures and test functions

`complexGroup_borelSpace` proves that the measurable structure that Mathlib puts on the units,
the one induced from `MatrixAlgebra n`, is the Borel structure of
\(\mathrm{GL}_n(\mathbb C)\). The private lemma `isEmbedding_val` shows that the inclusion of the
units is an embedding: matrix inversion is continuous at invertible matrices, so
`Units.isEmbedding_val_mk'` applies. Then `borel_comap` gives the claim. Spaces of left cosets
`LeftQuotient H` get their Borel structure from `quotientMeasurableSpace`, and
`quotient_borelSpace` records that it is Borel. Both are used as local instances.

`IsTestFunction coord f` says that \(f\) has compact support and is the restriction, through the
matrix coordinates `coord`, of a smooth (`ContDiff ℝ ∞`) function of the \(n^2\) complex entries.
On \(\mathrm{GL}_n(\mathbb C)\) the coordinates are the inclusion. On the unitary group, they are
the inclusion followed by the inclusion of \(\mathrm{GL}_n(\mathbb C)\).

`IsBiFinite K f` says that the two-sided translates \(x\mapsto f(kxk')\), \(k,k'\in K\), span a
finite-dimensional space. This is \(K\)-finiteness on the left and on the right, the condition
defining Clozel's space \(C_c^\infty(G,K)\) (printed p. 114). Spanning a finite-dimensional
space under both translations at once is equivalent to doing so under each separately, because
left and right translations commute.

## Orbital integrals and their measures

Twisted and ordinary orbital integrals are the Library's `twistedOrbitalIntegral` and
`orbitalIntegral` (module `Langlands.TraceFormula.TwistedOrbital`). They integrate
\(x\mapsto\varphi(x^{-1}\delta\,\theta(x))\) over the space of left cosets of the twisted
centralizer `twistedCentralizer θ δ`, the subgroup \(\{x : x^{-1}\delta\,\theta(x)=\delta\}\),
against a given quotient measure.

The measures are normalized by the trace form \(B(X,Y)=\operatorname{Re}\operatorname{tr}(XY)\)
of \(M_n(\mathbb C)\).

- `HasTraceDensity μH matrices V c`: for every real basis \(b\) of the Lie algebra \(V\), let
  \(Q_\varepsilon\) be the box \(|b^*_i|<\varepsilon\). The \(\mu_H\)-measure of the preimage of
  \(\exp(Q_\varepsilon)\), divided by the coordinate volume \((2\varepsilon)^{\dim V}\), tends to
  \(c\sqrt{|\det(B(b_i,b_j))|}\) as \(\varepsilon\to0^+\). So \(\mu_H\) is \(c\) times the
  Haar measure whose density at \(1\) is the volume form of \(|B|\) on \(V\).
- `unitaryCentralizerLie σ γ` is \(\{X:\sigma(X)=-X,\ X\gamma=\gamma X\}\), the Lie algebra of the
  centralizer of \(\gamma\) in the unitary group.
- `twistedCentralizerLie σ δ` is \(\{X : X+\delta\,\sigma(X)\,\delta^{-1}=0\}\)
  (`σ.twistLinear δ`), the Lie algebra of the twisted centralizer of \(\delta\). Since
  \(x\in\) `twistedCentralizer θ δ` means \(x=\delta\,\theta(x)\,\delta^{-1}\), differentiating
  gives \(X=-\delta\,\sigma(X)\,\delta^{-1}\).
- `OrbitMeasures μ H matrices V c` consists of a right invariant Haar measure on the centralizer
  \(H\) with trace density \(c\), and a quotient measure on `LeftQuotient H` that is compatible
  with \(\mu\) and the centralizer measure. Compatibility is `QuotientIntegration.IsCompatible`:
  the Weil integration formula for compactly supported continuous functions, together with
  regularity and right invariance.

Trace-form normalization with one common constant \(c\) on both sides is the matching of
measures that Clozel's association requires. Suppose \(\gamma\in U\) is regular and
\(g\,\delta\,\theta(\delta)\,g^{-1}=\gamma\).

1. Every \(x\) in the twisted centralizer \(T_{\delta\theta}\) commutes with
   \(\delta\,\theta(\delta)\). Applying \(\theta\) to \(x=\delta\theta(x)\delta^{-1}\) gives
   \(\theta(x)=\theta(\delta)\,x\,\theta(\delta)^{-1}\).
2. With \(c_0=g\,\delta\,\theta(g)^{-1}\) we have
   \(\theta(gxg^{-1})=c_0^{-1}\,gxg^{-1}\,c_0\). Both \(c_0\) and \(gxg^{-1}\) lie in the
   abelian centralizer of \(\gamma\), so conjugation by \(g\) maps \(T_{\delta\theta}\) into the
   centralizer \(T_\gamma\) of \(\gamma\) in \(U\). This is the canonical isomorphism of tori
   that Clozel uses.
3. Conjugation preserves the trace form, so measures with the same trace density correspond.

### Stable classes

`UnitaryStableClass σ μU γ c` is a finite family of points of \(U\) that represent, once each,
the \(U\)-conjugacy classes of the points of \(U\) conjugate to \(\gamma\) in
\(\mathrm{GL}_n(\mathbb C)\). Each representative comes with `OrbitMeasures` of density \(c\).
Its `stableOrbitalIntegral` is \(SO_\gamma(f)=\sum_i O_{\gamma_i}(f)\).

`TwistedStableClass σ μG δ c` is a finite family of points of \(\mathrm{GL}_n(\mathbb C)\) that
represent, once each, the \(\theta\)-conjugacy classes of the points \(\delta'\) whose norm is
conjugate to the norm of \(\delta\). Each representative comes with `OrbitMeasures` of density
\(c\). Its `stableOrbitalIntegral` is \(SO_{\delta\theta}(\varphi)=\sum_i O_{\delta_i\theta}(\varphi)\).

Stable \(\theta\)-conjugacy is conjugacy of norms in \(\mathrm{GL}_n(\mathbb C)\) (Clozel, printed
p. 128, after Kottwitz). Stable conjugacy in \(U\) is conjugacy in
\(U(\mathbb C)=\mathrm{GL}_n(\mathbb C)\), since regular centralizers there are connected.

### Association and the elliptic twisted orbital integrals

`IsAssociated σ μG μU φ f` is Clozel's (4.15), with absolute convergence included. For all
orbit measures of a common trace density \(c\):

- the orbit functions of \(f\) at regular \(\gamma\in U\), and of \(\varphi\) at \(\theta\)-regular
  \(\delta\) (regular norm), are integrable;
- (4.15)(i): \(SO_\gamma(f)=0\) if the regular point \(\gamma\) is not conjugate to any norm, and
  \(SO_\gamma(f)=SO_{\delta\theta}(\varphi)\) for every \(\delta\) whose norm is conjugate to
  \(\gamma\);
- (4.15)(ii): \(O_{\delta\theta}(\varphi)=0\) at every \(\theta\)-regular \(\delta\) whose norm is
  conjugate to no point of \(U\).

`HasEllipticTwistedOrbitalIntegrals σ μG φ` records the two properties of a twisted
Euler–Poincaré function used in the proof of Lemme 4.5 (printed pp. 124–125):

- at a \(\theta\)-regular \(\delta\) whose norm is not elliptic, \(O_{\delta\theta}(\varphi)=0\);
- at a \(\theta\)-regular \(\delta\) whose norm is elliptic, \(O_{\delta\theta}(\varphi)\) takes the
  same value at every \(\delta'\) whose norm is conjugate to that of \(\delta\), for orbit measures
  of a common trace density.

The second property makes the sum over \(H^1(\mathbb R,I_\eta)\) in (4.12) vanish for
\(\kappa\ne1\).

## Representations and traces

`HasTrace action μ f B t` says that the operator \(T\) with
\(Tx=\int f(g)\,\pi(g)(Bx)\,d\mu(g)\), computed vectorwise with Bochner-integrable integrands,
is trace class with `operatorTrace T = t`. With \(B=1\) this is \(\operatorname{tr}\pi(f)=t\).
With \(B\) an intertwiner \(A\) of \(\pi\) with \(\pi\circ\theta\), it is the twisted trace
\(\operatorname{tr}(\pi(f)A)=t\).

### Representations of \(\mathrm{GL}_n(\mathbb C)\)

`complexification X` is the map \(X\mapsto(X,\bar X)\) from \(\mathfrak{gl}_n(\mathbb C)\), viewed
as a real Lie algebra, to \(\mathfrak{gl}_n(\mathbb C)\times\mathfrak{gl}_n(\mathbb C)\) =
`HarrisUnitaryLieAlgebra n Bool`. Here \(\bar X\) is the entrywise conjugate, `false` indexes
the holomorphic factor and `true` the antiholomorphic one. A representation
\(g\mapsto\rho_1(g)\otimes\rho_2(\bar g)\), with \(\rho_1,\rho_2\) holomorphic, differentiates
to \(X\mapsto d\rho_1(X)\otimes1+1\otimes d\rho_2(\bar X)\).

`ComplexGroupRepresentation n` is a unitary, continuous, topologically irreducible
representation of \(\mathrm{GL}_n(\mathbb C)\) on a Hilbert space. It carries an action of
\(\mathfrak{gl}_n(\mathbb C)\times\mathfrak{gl}_n(\mathbb C)\) on the \(U(n)\)-finite vectors
(`complexFinite`). This action is obtained by differentiating the group action along curves:
if \(c(0)=1\) and the matrix entries of \(c\) have derivatives the entries of \(X\)
(`IsComplexTangent`), then \(t\mapsto\pi(c(t))x\) has derivative
\(\mathrm{lie}(X,\bar X)\,x\) at \(0\).

`HasInfinitesimalCharacterOfWeight π wt` says that the centre of the enveloping algebra of
\(\mathfrak{gl}_n(\mathbb C)\times\mathfrak{gl}_n(\mathbb C)\) acts on the module through \(\pi\)
by the scalars by which it acts on an irreducible finite-dimensional representation of highest
weight `wt`. Highest weights follow `IsHarrisUnitaryHighestWeight`, for the upper triangular
Borel subalgebra.

`baseChangeWeight κ` is \((-w_0\kappa,\kappa)\): it is
\((-\kappa(n-1),\dots,-\kappa(0))\) on the holomorphic factor and \(\kappa\) on the antiholomorphic
factor. It is the highest weight of the base change of the dual \(\xi^\vee\) of a representation
\(\xi\) of \(U\) of highest weight \(\kappa\). For \(n=1\), base change of \(u\mapsto u^{-k}\) is
\(z\mapsto(z/\bar z)^{-k}=z^{-k}\bar z^{k}\).

`HasTwistedTracesOfWeight σ μG wt φ` says the following. Let \(\Pi\) be a
`ComplexGroupRepresentation` and \(A\) a nonzero bounded operator with
\(A\,\Pi(g)=\Pi(\theta g)\,A\) for all \(g\).

- If \(\Pi\) has the infinitesimal character of highest weight `wt`, the twisted trace
  \(\operatorname{tr}(\Pi(\varphi)A)\) exists and is nonzero.
- If it does not, the twisted trace exists and is zero.

Representations that are not \(\theta\)-stable have no such \(A\) and impose no condition.

### Representations of \(U(n-1,1)\) and their Euler–Poincaré characteristic

`NoncompactRepresentation n` is a unitary, continuous, topologically irreducible representation
of \(U(n-1,1)\) on a Hilbert space. Its \(K\)-finite vectors (`noncompactFinite`) form a
\((\mathfrak g,K)\)-module for `harrisUnitaryPair n Unit ()`, with the Lie action obtained by
differentiating along tangent curves (`IsHarrisUnitaryTangent`).

`NoncompactRepresentation.eulerPoincare P ξK ξ` is
\(\sum_{i=0}^{2(n-1)}(-1)^i\dim H^i(\mathfrak g,K;P\otimes W)\), computed with
`harrisUnitaryTensorCohomology`. Here \(2(n-1)=\dim_{\mathbb R}\mathfrak p\) bounds the degrees of
relative Lie algebra cohomology.

For the compact case, `IsUnitaryTangent σ c X` and `IsUnitaryDifferential σ ξK ξ` are the
analogues, for any involution \(\sigma\), of `IsHarrisUnitaryTangent` and
`IsHarrisUnitaryDifferential`.

## The statements

`NoncompactPlacePair n` reads as follows. Let \(n\ge1\), let \(\kappa\) be strictly decreasing,
and let \((W,\xi_K,\xi)\) be an irreducible finite-dimensional representation of \(U(n-1,1)\)
whose differential \(\xi\) has highest weight \(\kappa\). For all Haar measures \(\mu_G\) on
\(\mathrm{GL}_n(\mathbb C)\) and \(\mu_U\) on \(U(n-1,1)\), there are test functions \(\varphi\)
and \(f\), with \(\varphi\) finite on both sides under \(U(n)\) and \(f\) finite on both sides
under `harrisUnitaryK n Unit ()`, such that:

- (i) `HasTwistedTracesOfWeight` holds for \(\varphi\) and the weight `baseChangeWeight κ`;
- (ii) for some constant \(c\ne0\), every `NoncompactRepresentation` \(P\) has
  \(\operatorname{tr}P(f)=c\cdot\mathrm{EP}(P\otimes\xi)\);
- (iii) \(\varphi\) and \(f\) are associated (`IsAssociated`);
- (iv) `HasEllipticTwistedOrbitalIntegrals` holds for \(\varphi\).

`CompactPlacePair n` reads as follows. With the same data for \(U(n)\) (the differential
condition being `IsUnitaryDifferential`), let
\(f(u)=\operatorname{tr}\xi_K(u)/\mu_U(U(n))\). For all Haar measures \(\mu_G\) and \(\mu_U\),
there is a test function \(\varphi\), finite on both sides under \(U(n)\), satisfying (i), and
\(\varphi\) and \(f\) are associated.

The measures are quantified before the test functions because scaling \(\mu_G\) or \(\mu_U\)
scales the orbital integrals and traces of a fixed function.

## Source and why the statements hold

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
\(\mathrm{GL}(n)\)*, Publ. Math. IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`.
Clozel writes the rational coefficient system of the unitary side so that it has the
infinitesimal character of the packet. Here \(\xi\) is the system in which the cohomology is
taken, which is the dual of Clozel's system. So Clozel's statements apply with his system equal
to \(\xi^\vee\).

**(i)** This is Prop. 3.6 (printed pp. 113–114), which rests on Prop. 3.7 (Wallach, Labesse;
pp. 114–116) and Prop. 3.5 (p. 110). Both propositions produce \(\varphi\) in
\(C_c^\infty(G,K)\), the smooth compactly supported functions that are \(K\)-finite on both
sides, with \(K=U(n)\). This is the bi-finiteness required of \(\varphi\).

- Prop. 3.7 gives a twisted Euler–Poincaré function: a compactly supported bi-\(K\)-finite
  \(\varphi\) with \(\operatorname{tr}(\rho(\varphi)I_\theta)=\mathrm{ep}(\theta,\rho\otimes\xi)\)
  for every irreducible tempered \(\rho\). Here \(\xi\) is Clozel's \(\theta\)-stable coefficient
  system of \(\mathrm{GL}_n(\mathbb C)\), extended to \(\theta\) by an operator \(\theta_\xi\). The
  proof (pp. 115–116) writes
  \(\mathrm{ep}(\theta,\rho\otimes\xi)\) as the integral of the character of \(\rho\) over
  \(K\times\theta\) against the character of the alternating sum of the
  \(\Lambda^i\mathfrak p\otimes\xi^\vee\), by the Euler–Poincaré principle for admissible
  modules. Convolving with an Arthur multiplier \(\alpha\) then gives a compactly supported
  bi-\(K\)-finite \(\varphi\) with
  \(\operatorname{tr}(\rho(\varphi)I_\theta)=\hat\alpha(\chi_\rho)\,\mathrm{ep}(\theta,\rho\otimes\xi)\),
  where \(\chi_\rho\) is the infinitesimal character of \(\rho\), and \(\hat\alpha=1\) at the
  infinitesimal character \(\chi_0\) that Wigner's lemma attaches to \(\xi\): by that lemma,
  \(\mathrm{ep}(\theta,\rho\otimes\xi)=0\) when \(\chi_\rho\ne\chi_0\). Here \(\chi_0\) is the
  infinitesimal character of the representation \(\pi\) below, the one of highest weight
  `baseChangeWeight κ`.
- This argument is not specific to tempered \(\rho\). The Euler–Poincaré principle holds for
  every admissible \(\rho\) of finite length. Arthur's multipliers (Arthur, *A Paley–Wiener
  theorem for real reductive groups*, Acta Math. 150 (1983), Clozel's reference [2]) act on the
  induced representations, unitary or not, through their infinitesimal character, hence also
  on every irreducible admissible representation, since each is a subquotient of such an
  induced representation. A unitary irreducible \(\Pi\) is admissible (Harish-Chandra). If
  \(A\ne0\) intertwines \(\Pi\) with \(\Pi\circ\theta\), Schur's lemma gives \(A=aI_\theta\).
  So \(\operatorname{tr}(\Pi(\varphi)A)=0\) whenever the infinitesimal character of \(\Pi\) is not
  that of `baseChangeWeight κ`. This is the vanishing half of (i). It is the vanishing in
  (3.16) away from the infinitesimal character, extended from tempered to unitary
  representations.
- By Vogan's description of the tempered representations with cohomology (with Enright's
  results), only the tempered base change \(\pi\) of the discrete-series packet contributes.
  Prop. 3.5 shows that its twisted Euler–Poincaré characteristic is nonzero. Then (3.16) holds:
  \(\operatorname{tr}(\pi(\varphi)I_\theta)=1\), and the twisted trace vanishes at every other
  \(\theta\)-stable tempered representation.
- Since \(\kappa\) is strictly decreasing, the infinitesimal character of `baseChangeWeight κ`
  is \(\lambda+\rho\) with \(\lambda\) dominant, regular and integral. A unitary irreducible
  \(\Pi\) with this infinitesimal character is a module \(A_{\mathfrak q}(\lambda)\)
  (Salamanca-Riba, *On the unitary dual of real reductive Lie groups and the
  \(A_{\mathfrak q}(\lambda)\) modules: the strongly regular case*, Duke Math. J. 96 (1999)).
  The character \(\lambda\) of the Levi factor vanishes on its roots, so regularity forces
  \(\mathfrak q\) to be a Borel subalgebra, and \(\Pi\) is tempered.
- A tempered representation of \(\mathrm{GL}_n(\mathbb C)\) is induced from a unitary character
  \(z\mapsto z^{a_i}\bar z^{b_i}\) of the diagonal torus, with \(a_i+b_i\) imaginary. For the
  real parameters here this forces \(b_i=-a_i\), so the infinitesimal character determines the
  tempered representation, and \(\Pi=\pi\).
- If \(A\ne0\) intertwines \(\Pi\) with \(\Pi\circ\theta\), Schur's lemma gives \(A=a I_\theta\)
  with \(a\ne0\), so \(\operatorname{tr}(\Pi(\varphi)A)=a\ne0\). This is the nonvanishing half
  of (i).

The \(\theta\)-stability condition also fixes the positive part of the central character, which
is why a compactly supported \(\varphi\) can separate \(\pi\) from the other \(\theta\)-stable
tempered representations.

**(ii)** This is Cor. 3.11 (printed p. 118). There \(f=\frac1N\sum_{\rho\in\Pi_\theta}f_\rho\) is
the mean of the pseudo-coefficients of the discrete-series packet \(\Pi_\theta\) of Lemme 3.8
(pp. 116–117), and for every admissible representation \(\rho\) of finite length,
\[
\operatorname{tr}\rho(f)=\frac{(-1)^{pq}}{N}\,\mathrm{ep}(\mathfrak u,K;\rho\otimes\xi).
\]
Here \(pq=n-1\) is half the dimension of \(G/K\) (Lemme 3.9, p. 118), and \(\xi\) is written in
the convention of this file. The function \(f\) lies in \(C_c^\infty(U(\mathbb R),K)\), as
Clozel requires at (3.19) (printed p. 118): the pseudo-coefficients \(f_\rho\) of
Clozel–Delorme (Clozel's reference [12]) are smooth, compactly supported and \(K\)-finite on
both sides, and so is their mean. This is the bi-finiteness required of \(f\).

**(iii)** Lemme 3.10 (pp. 118–119) shows that this \(f\) is associated to \(\varphi\) in the sense
of (3.19). The proof takes some associated \(f_0\), whose existence is due to Shelstad and
Bouaziz. Real base change character identities and the Weyl integration formula show that
\(f_0\) and \(f\) have the same traces on tempered packets. Shelstad's density theorem then gives
equal stable orbital integrals. Condition (4.15)(ii) (printed p. 125) holds for twisted
Euler–Poincaré functions, as Clozel notes at (4.15).

**(iv)** In the proof of Lemme 4.5 (pp. 124–125), Lemme 3.10 is used to show two things about
the twisted orbital integrals of a twisted Euler–Poincaré function. They vanish at
\(\theta\)-regular points with non-elliptic norm. At elliptic norms they equal the orbital
integrals of the packet mean: constant for trivial coefficients and, in general, up to sign,
the character of the rational representation at the norm. Either way they are invariant under
stable \(\theta\)-conjugacy.

**Compact places.** For \(U=U(n)\) the packet is \(\{\xi^\vee\}\), \(N=1\) and \(pq=0\). By Schur
orthogonality, \(f=\operatorname{tr}\xi_K/\mu_U(U(n))\) satisfies
\(\operatorname{tr}\rho(f)=1\) for \(\rho\cong\xi^\vee\) and \(0\) for every other irreducible
\(\rho\). So \(f\) is the pseudo-coefficient of \(\xi^\vee\), and Prop. 3.6 and Lemme 3.10 apply
as above. This file does not prove the orthogonality computation.

**Use in the descent.** Lemme 4.6 (printed p. 126) is the identity
\(\operatorname{tr}(R(\varphi)I_\theta)=\tfrac12\operatorname{tr}r(f)\) for factorizable test
functions \(\varphi=\otimes\varphi_v\) and \(f=\otimes f_v\) under three hypotheses:

- \(\varphi_v\) and \(f_v\) are associated at every place \(v\);
- the archimedean components of \(\varphi\) are twisted Euler–Poincaré functions;
- at some place \(v_0\), the ordinary orbital integrals \(O_\gamma(f_{v_0})\) vanish whenever
  \(\gamma\) is not regular elliptic, and the twisted orbital integrals
  \(O_{\delta\theta}(\varphi_{v_0})\) vanish whenever the norm \(N\delta\) is not regular
  elliptic.

The third hypothesis covers singular points as well as regular ones, and the clauses (iii) and
(iv) of this file do not supply it: they concern only regular points and regular norms. For
example, the compact test function \(\operatorname{tr}\xi_K/\mu_U(U(n))\) has a nonzero orbital
integral at the identity, which is singular for \(n>1\). In the proof of Prop. 4.11 (printed
p. 129) Clozel makes this a separate choice. Before applying Lemme 4.6 in (4.17), he takes
\(\varphi_v\) and \(f_v\) at one place of \(S\) (for example the finite place \(v_0\) of
Hypothèse 3.1) to be supported in the \(\theta\)-elliptic regular and the elliptic regular
elements. So that hypothesis is a condition at a finite place, outside the scope of this file.

The construction on pp. 126–130 uses the nonvanishing half of (i) to see that the representation
being descended contributes to the left side. It uses the vanishing half right after (4.18)
(printed p. 129): since the archimedean components of \(\varphi\) are twisted
pseudo-coefficients, every representation contributing to the twisted trace has a fixed
infinitesimal character at the archimedean places, so for fixed ramification only finitely
many representations contribute, and the expansion (4.19) is a finite sum. A unitary representation of \(U(n-1,1)\) with
\(\operatorname{tr}P(f)\ne0\) has nonzero Euler–Poincaré characteristic by (ii), hence nonzero
cohomology with coefficients in \(\xi\).

## Differences from the source

The statements are weaker than Clozel's in the following ways.

- (i) is required only for unitary irreducible representations. On the infinitesimal character
  of `baseChangeWeight κ` it gives nonvanishing instead of the value \(1\) of (3.16) for the
  normalized \(I_\theta\). Off that infinitesimal character it gives vanishing, which (3.16)
  states for tempered representations and the proof of Prop. 3.7 gives for all admissible
  irreducible ones.
- (ii) is required only for unitary irreducible representations, while Cor. 3.11 holds for
  admissible representations of finite length.
- The measures are arbitrary Haar measures with trace-form normalized orbit measures, and
  association is required for every such choice and every family of stable-class
  representatives.
- The Paley–Wiener theorem, the pseudo-coefficients of single discrete series, the
  classification of packets and the transfer of Shelstad and Bouaziz are not stated. Only the
  consequences above enter.
