# Level-uniform singularities of torus intertwining operators and the constant term

The module `CentralCoverTorusIntertwiningSingularities` states two results about split
torus inducing data on finite central coverings. Its setting is that of
`CoverTorusCommonDomainStatement`.

- `CoverTorusConstantTermCriterionStatement` is the constant-term criterion. It is stated
  for every finite central covering with lifts of the rational points and of the adelic
  unipotent radicals.
- `CoverTorusIntertwiningSingularitiesFor` is the level-uniform location of the
  singularities of the intertwining operators. It is a property of one covering datum and
  is not asserted for all coverings.

The module also contains the helper definitions both statements use, and three short
theorems about them. It does not prove the two statements.

## Covering datum

`CoverTorusIntertwiningSingularitiesFor F G E π σ` takes a covering datum as bare
arguments:

- the number field \(F\) and the group scheme \(G\), with `IsAffineHom G.X.hom` and
  `IsAffine G.X.left`;
- the topological group \(E\);
- the projection \(\pi : E \to G(\mathbb A_F)\) and the lift
  \(\sigma : G(F) \to E\).

After the datum, the property quantifies, in this order, over:

1. an instance `LocallyOfFiniteType G.X.hom`;
2. the parabolic data: group schemes \(P, M, U\) and the commutative group scheme \(A\)
   with `IsAffine P.X.left` and `LocallyOfFiniteType P.X.hom`, the closed immersion
   \(p : P \to G\), the maps \(\iota_U : U \to P\), \(l : M \to P\), \(a : A \to M\), the
   root presentation `r` with its instances, and the split torus hypotheses `hA`, `hT`;
3. the hypotheses `IsConnectedReductive G` and
   `LeviSubgroup.IsGeometricUnipotentRadical iU`;
4. the unipotent lift `jU` of the adelic points of the unipotent radical, with
   `IsUnipotentLift π σ _ jU`;
5. the compact subgroup \(K\) with `IsIwasawaCompact p K`, the matrix representation
   `rho`, the smoothness and calculus data `hsmooth`, `hcalc`, and the hypotheses
   `IsMaximalCompactSubgroup F G K` and `IsClosedSubgroup rho`;
6. the subgroup \(H \le E\), the character \(\chi\) and
   `IsCoverTorusInducingCharacter π p l σ H χ`.

The hypotheses `IsFiniteCentralCovering π` and `IsRationalLift π σ` are not part of the
property; results about it take them as separate hypotheses.

## Helper definitions

Throughout, \(P\) is a parabolic with split torus Levi \(M\) and root presentation `r`, and
\(\chi\) is an inducing character in the sense of `IsCoverTorusInducingCharacter`. The
symbol \(\mathcal S\) denotes the compact-finite sections
`coverCompactFiniteTorusSections`.

- `IsCoverEisensteinFrechetContinuation` says that \(E'\) continues the Eisenstein series
  of one section \(\varphi\) in the form of the conclusion of
  `CoverEisensteinMeromorphicContinuationStatement`. Two conditions are imposed.
  - \(E'(\lambda) = E(\varphi,\lambda)\) for sufficiently regular \(\lambda\).
  - Near each point, in every linear coordinate system, \(E'\) is meromorphic into one
    Fréchet space `UniformGrowthFrechetSpace`, with automorphic values on a local domain
    of holomorphy.

  The body is copied from that statement.
- `IsCoverSmoothEisensteinContinuationOn` imposes the three conditions of
  `CoverSmoothEisensteinMeromorphicContinuationFor` on one section \(\varphi\), one
  continuation \(E'\) and a given domain \(D\).
  - \(E'\) is meromorphic in linear coordinates with domain of holomorphy \(D\), and it
    agrees with \(E(\varphi,\lambda)\) for sufficiently regular \(\lambda\).
  - Its values on \(D\) are smooth automorphic functions.
  - Near each point it is meromorphic into `UniformGrowthFrechetSpace`, with regular set
    the inverse image of \(D\).

  `coverSmoothEisensteinMeromorphicContinuationFor_iff` proves the following
  equivalence. `CoverSmoothEisensteinMeromorphicContinuationFor` holds for a space
  \(S\) if and only if there is one domain \(D\) such that every \(\varphi \in S\) has a
  continuation satisfying `IsCoverSmoothEisensteinContinuationOn` with that \(D\). The
  backward direction chooses one continuation for each section.
- `CoverTorusIntertwiningContinuationOn` takes a set \(S\) of sections and a domain
  \(D\). It quantifies over the following data:
  - every Weyl conjugation \(w\) from \(P\) to an associated parabolic \(Q\) with split
    torus Levi \(M'\);
  - every lift \(\iota_V\) of the adelic points of the unipotent radical of \(Q\);
  - every Iwasawa decomposition \(G(\mathbb A_F)=Q(\mathbb A_F)K\)
    (`IsIwasawaCompact q K`);
  - every inducing character \(\chi'\) for \(Q\) that is the conjugate of \(\chi\) by
    \(\sigma(w)\).

  For all such data it asserts what `CoverSmoothIntertwiningMeromorphicContinuationFor`
  asserts, with the domain \(D\) fixed. That is, there are continuations of the
  operators \(M(w,\lambda)\varphi\), \(\varphi \in S\), with domain of holomorphy
  \(D\). They agree with the intertwining integrals for sufficiently regular
  \(\lambda\), and their values on \(D\) lie in `coverSmoothTorusSections` for
  \(\chi'\). The data and hypotheses on the side of \(Q\) are those of
  `CoverTorusIntertwiningCommonDomainStatement`.
  `CoverTorusIntertwiningContinuationOn.mono` proves that the condition passes to
  subsets of \(S\).
- `rootHyperplaneFamilyComplement r hA hT roots Z` takes a finite set `roots` of
  characters of \(A\) and sets \(Z_\beta \subseteq \mathbb C\). It is the set of
  parameters \(\lambda\) with
  \[
    B(\lambda,\beta) \notin \overline{Z_\beta} \qquad \text{for every } \beta \in
    \texttt{roots},
  \]
  where \(B(\lambda,\beta)\) is `r.rootFunctional hA hT β λ`, the complex-linear form
  whose zero set is the root hyperplane \(\langle\lambda,\beta^\vee\rangle=0\). This is the
  complement of the families of parallel root hyperplanes \(B(\lambda,\beta)=c\) with
  \(c \in \overline{Z_\beta}\).

  `rootHyperplaneFamilyComplement_isOpen_dense` assumes that each root functional
  \(B(\cdot,\beta)\), \(\beta \in \texttt{roots}\), is nonzero and that each closure
  \(\overline{Z_\beta}\) has empty interior. Under these hypotheses it proves that the set
  is open and dense in every linear coordinate system.

  The proof writes the inverse image under a coordinate system \(e\) as the finite
  intersection of the sets \(g_\beta^{-1}(\mathbb C\setminus\overline{Z_\beta})\), where
  \(g_\beta = B(e(\cdot),\beta)\). Each \(g_\beta\) is a continuous linear functional on
  \(\mathbb C^n\). It is nonzero, hence surjective, hence an open map by the open mapping
  theorem. So each set in the intersection is open, and it is dense as the inverse image
  of a dense set under an open map. A finite intersection of dense open sets in
  \(\mathbb C^n\) is dense (`dense_biInter_of_isOpen`).

## The constant-term criterion

`CoverTorusConstantTermCriterionStatement` is stated in the setting of
`CoverTorusEisensteinCommonDomainStatement`, for every finite central covering with
rational and unipotent lifts. Take the following data:

- a compact-finite section \(\varphi \in \mathcal S\);
- a continuation \(E'\) of its Eisenstein series with
  `IsCoverEisensteinFrechetContinuation`;
- a set \(D\) of parameters that is open and dense in every linear coordinate system.

Suppose that `CoverTorusIntertwiningContinuationOn` holds for \(\{\varphi\}\) and \(D\).
Thus every intertwining operator \(M(w,\lambda)\varphi\) to an associated parabolic, for
every conjugate character, has a continuation that is holomorphic on \(D\) and has values
on \(D\) in the smooth sections for the conjugate character. The statement then asserts
that the Eisenstein series of \(\varphi\) has a continuation \(E''\) with domain of
holomorphy \(D\). This continuation satisfies the conditions of
`CoverSmoothEisensteinMeromorphicContinuationFor`
(`IsCoverSmoothEisensteinContinuationOn`).

Thus a pole of the Eisenstein series of torus data is a pole of one of the intertwining
operators, which make up its constant term. The criterion is stated with the continuation
\(E'\) as a hypothesis, so it does not contain the meromorphic continuation of the series.

### Mathematical origin

Mœglin and Waldspurger work with a finite central covering of \(G(\mathbb A_F)\) in which
\(G(F)\) and the adelic unipotent radicals lift (I.1.1, printed p.2, and I.1.3, printed
pp.3–4). They fix a maximal compact subgroup \(K\) of \(G(\mathbb A_F)\) and a minimal
parabolic subgroup \(P_0 = M_0U_0\), and they require (I.1.4, printed p.4):

- (i) \(G(\mathbb A_F) = P_0(\mathbb A_F)K\);
- (ii) for every standard parabolic subgroup \(P' = M'U'\),
  \(P'(\mathbb A_F) \cap K = (M'(\mathbb A_F) \cap K)(U'(\mathbb A_F) \cap K)\), and
  \(M'(\mathbb A_F) \cap K\) is a maximal compact subgroup of \(M'(\mathbb A_F)\).

Here \(P_0 = P\) and \(M_0 = M\). The compact subgroup of the Lean statement is maximal
and satisfies (i), but it need not satisfy (ii). For example, for the upper triangular
Borel subgroup of \(\mathrm{GL}_2\) over \(\mathbb Q\), take \(K_p = \mathrm{GL}_2(\mathbb
Z_p)\) and \(K_\infty = n\,\mathrm O(2)\,n^{-1}\) with \(n = \left(\begin{smallmatrix}1 &
1\\ 0 & 1\end{smallmatrix}\right)\). Then \(B(\mathbb R) \cap K_\infty\) contains
\(n\,\mathrm{diag}(1,-1)\,n^{-1} = \left(\begin{smallmatrix}1 & -2\\ 0 &
-1\end{smallmatrix}\right)\), which is not diagonal, while \(U(\mathbb R) \cap K_\infty\) is
trivial. The paragraph **Change of compact** below reduces the criterion to a maximal
compact subgroup \(K^\natural\) with (i) and (ii). The results below are applied with
\(K^\natural\). They hold in that setting, for \(G\) and for its standard Levi subgroups
\(M'\) with the restricted covering and the compact subgroups
\(M'(\mathbb A_F) \cap K^\natural\). For a standard Levi subgroup \(M\), \(\widetilde M\)
denotes the inverse image of \(M(\mathbb A_F)\).

- **I.3.4 (printed p.45).** For a standard parabolic subgroup \(P' = M'U'\), let
  \(C_0(U'(\mathbb A)M'(F)\backslash G)\) be spanned by the functions
  \(g \mapsto b(m_{P'}(g))\phi_0(g)\), with \(\phi_0\) a cuspidal automorphic form on
  \(U'(\mathbb A)M'(F)\backslash G\) and \(b\) smooth with compact support on
  \(M'^1\backslash M'\). The cuspidal component along \(P'\) of a measurable function
  \(f\) of moderate growth on \(G(F)\backslash G\) is the linear form
  \(\varphi \mapsto \int_{U'(\mathbb A)M'(F)\backslash G}\overline{f_{P'}(g)}\,
  \varphi(g)\,dg\) on that space, where \(f_{P'}\) is the constant term along \(P'\).
  *Proposition:* if the cuspidal components of \(f\) along all standard parabolic
  subgroups, \(G\) included, vanish, then \(f\) is zero almost everywhere.
- **I.2.18 (printed pp.39–40) and I.3.3 (1) (printed pp.43–44).** An automorphic form on
  \(U(\mathbb A)M(F)\backslash G\) is cuspidal if its constant terms along all standard
  parabolic subgroups \(Q\) with \(P_0 \subseteq Q \subsetneq P\) vanish; \(P_0\) itself
  is included when \(P \ne P_0\). For an automorphic form
  \(\phi\) with a central character there is a unique cuspidal \(\phi_{\mathrm{cusp}}\)
  with \((\phi_0,\phi_{\mathrm{cusp}}) = (\phi_0,\phi)\) for the cuspidal forms
  \(\phi_0\) of the paired central character (I.2.18 (1)); this is the cuspidal
  projection of IV.1.9 (b)(ii) below. Every cuspidal form is a finite sum of products
  of polynomials in \(H_M\) with cuspidal forms having central characters (I.3.3 (1)).
- **I.2.17 (printed p.37) and II.1.1 (printed pp.78–80).** For a function \(\phi\) on
  \(U(\mathbb A)M(F)\backslash G\) and \(k \in K\), I.2.17 sets
  \(\phi_k(m) = m^{-\rho_P}\phi(mk)\) on \(\widetilde M\), where \(\rho_P\) is the half-sum
  of the roots of \(M\) in \(\mathrm{Lie}\,U\) and \(m^{\rho_P} = m_P(m)^{\rho_P}\). Let
  \(\pi_0\) be an irreducible automorphic subrepresentation of \(\widetilde M\). The space
  \(A(U(\mathbb A)M(F)\backslash G)_{\pi_0}\) consists of the automorphic forms \(\phi\)
  on \(U(\mathbb A)M(F)\backslash G\) such that, for every \(k \in K\), the normalized
  slice \(\phi_k\) lies in the \(\pi_0\)-isotypic part of the automorphic forms on
  \(\widetilde M\). For an unramified character \(\lambda\), II.1.1 (2) (printed p.79)
  gives \(A(U(\mathbb A)M(F)\backslash G)_{\pi_0\otimes\lambda} =
  \lambda\,A(U(\mathbb A)M(F)\backslash G)_{\pi_0}\), where
  \((\lambda\phi)(g) = m_P(g)^\lambda\phi(g) = \exp\langle\lambda,H_P(g)\rangle\,\phi(g)\).
  The class \(\mathfrak P\) of \(\pi_0\) is
  its orbit under the unramified characters of \(\widetilde M\) that are trivial on the
  group \(Z_G\) of II.1.1. Its complex structure comes from \((\mathfrak a_M^G)^*_{\mathbb C}\),
  which for a torus \(M\) is the span of the roots. All members of \(\mathfrak P\) have the
  same central character \(\xi\) on \(Z_G\), and \((M,\mathfrak P)\) is a cuspidal datum
  of central character \(\xi\). The results below are stated for one cuspidal datum, that
  is, for one isotypic class and one central character.
- **II.1.5, Proposition (printed pp.85–86).** For \(\phi_\pi \in
  A(U(\mathbb A)M(F)\backslash G)_\pi\), the Eisenstein series is
  \(E(\phi_\pi,\pi)(g) = \sum_{\gamma \in P(F)\backslash G(F)} \phi_\pi(\gamma g)\). For a
  cuspidal datum, the series \(E(\lambda\phi,\pi_0\otimes\lambda)\) converges normally when
  \(\langle \mathrm{Re}\,(\pi_0\otimes\lambda), \alpha^\vee\rangle >
  \langle \rho_P, \alpha^\vee\rangle\) for the simple roots \(\alpha\).
- **II.1.6 (i) (printed pp.87–88).** For \(\pi \in \mathfrak P\) in the domain of
  convergence and \(\phi_\pi \in A(U(\mathbb A)M(F)\backslash G)_\pi\), the intertwining
  integral \(M(w,\pi)\phi_\pi\) converges and lies in
  \(A(U_w(\mathbb A)M_w(F)\backslash G)_{w\pi}\), where \(M_w = wMw^{-1}\) and \(U_w\) is
  the unipotent radical of the standard parabolic subgroup \(P_w\) with Levi subgroup
  \(M_w\). Its isotype \(w\pi\) varies with \(\pi\). With \(\pi = \pi_0\otimes\lambda\)
  and \(\phi_\pi = \lambda\phi\) for a fixed \(\phi \in A(U(\mathbb A)M(F)\backslash
  G)_{\pi_0}\), it is the untwisted function
  \((-w\lambda)M(w,\pi_0\otimes\lambda)(\lambda\phi)\) that lies in the fixed space
  \(A(U_w(\mathbb A)M_w(F)\backslash G)_{w\pi_0}\) (proof of II.1.6 (ii), printed p.88,
  and IV.1.4 below).
- **II.1.7 (printed pp.91–93; the Proposition on p.92).** \(W(M)\) is the set of elements \(w\) of the
  Weyl group of minimal length modulo the Weyl group of \(M\) such that \(wMw^{-1}\) is a
  standard Levi subgroup. Let \(\pi \in \mathfrak P\) be in the domain of convergence, let
  \(\phi_\pi \in A(U(\mathbb A)M(F)\backslash G)_\pi\), and let \(P' = M'U'\) be a
  standard parabolic subgroup.
  - (i) If \(M'\) is conjugate to \(M\), the constant term along \(P'\) of
    \(E(\phi_\pi,\pi)\) is the sum of the \(M(w,\pi)\phi_\pi\) over the \(w \in W(M)\)
    with \(wMw^{-1}=M'\).
  - (ii) In general it is the sum of the \(E^{M'}(M(w,\pi)\phi_\pi, w\pi)\) over
    \[
      W(M,M') = \{w \in W : w^{-1}\alpha > 0 \text{ for all } \alpha \in R^+(T_0,M'),
      \text{ and } wMw^{-1} \text{ is a standard Levi subgroup of } M'\},
    \]
    and it is zero if \(W(M,M')\) is empty. For \(w \in W(M,M')\), \(M' \cap P_w\) is
    the standard parabolic subgroup of \(M'\) with Levi subgroup \(M_w\) (II.1.7 (5),
    printed p.93), and \(E^{M'}(\psi, w\pi)(g)\) is the sum of the \(\psi(\gamma g)\) over
    \(\gamma \in (M'(F)\cap P_w(F))\backslash M'(F)\), a function on
    \(U'(\mathbb A)M'(F)\backslash G\) (the unfolded formula ending the proof, printed
    p.93). For proper \(M'\), the restriction of \(w\pi\) to the centre \(Z_{M'}\) of
    \(M'\) can vary as \(\pi\) runs through \(\mathfrak P\), so the Levi argument in Step 2
    separates off a central twist (*Central twist on \(M'\)*). For \(M' = G\), the twists in
    the orbit \(\mathfrak P\) are trivial on \(Z_G\) (II.1.1, printed pp.79–80) and \(w\)
    acts trivially on \(Z_G\), so every \(w\pi\) has the fixed central character \(\xi\) of
    the original datum on \(Z_G\).

  When \(M = M_0\) is a maximal split torus, \(W(M)\) is the whole Weyl group,
  \(M_w = M\) and \(P_w = P\) for every \(w\), and \(W(M,M')\) is the set of
  \(w\) with \(w^{-1}\alpha > 0\) for the positive roots \(\alpha\) of \(M'\), that is,
  the representatives of minimal length of \(W_{M'}\backslash W\).

  The Library's `intertwiningOperator` is normalized by the height factor of the target
  parabolic \(Q\). Its value \(M(w,\lambda)\varphi(x)\) at a point \(x\) of \(E\) is
  \(m_Q(\pi(x))^{-w\lambda}\) times the intertwining integral of the twisted section, with
  \(w\lambda\) = `weylParameter l c π' λ` and \(m_Q(\cdot)^{\mu}\) = `hK'.heightPower μ`.
  The heights are those of the compact subgroup \(K\) of the statement.
  So the term for \(w\) in (i) is \(m_Q(\pi(x))^{w\lambda}\,M(w,\lambda)\varphi(x)\). For
  fixed \(x\), the factor \(m_Q(\pi(x))^{w\lambda}\) is an entire, nowhere vanishing
  function of \(\lambda\).
- **IV.1.1–IV.1.6 (printed pp.135–138).** Fix a cuspidal datum \((M,\mathfrak P)\) of
  central character \(\xi\) and a finite set \(\mathfrak F\) of \(K\)-types, stable under
  contragredients. For each \(\pi \in \mathfrak P\), the space \(A(M,\pi)_{\mathfrak F}\) is
  finite-dimensional, and the Eisenstein series is an operator \(E(\pi)\) from it to the
  Fréchet space \(L^2_{\xi,\mathrm{loc}}\). Families at different points are compared
  through the isomorphisms \(\phi \mapsto \lambda\phi\) from \(A(M,\pi)_{\mathfrak F}\)
  onto \(A(M,\pi\otimes\lambda)_{\mathfrak F}\):
  - (IV.1.3, printed pp.136–137) \(E\) is holomorphic if, near every \(\pi\),
    \(\lambda \mapsto E(\pi\otimes\lambda)\circ\lambda\) is holomorphic with values in
    \(\mathrm{Hom}(A(M,\pi)_{\mathfrak F}, L^2_{\xi,\mathrm{loc}})\). A family of sections
    \(\phi(\pi) \in A(M,\pi)_{\mathfrak F}\) is holomorphic if
    \(\lambda \mapsto (-\lambda)\phi(\pi\otimes\lambda)\) is holomorphic with values in
    \(A(M,\pi)_{\mathfrak F}\).
  - (IV.1.4, printed p.137) For \(w \in W(M)\) and \(M_w = wMw^{-1}\), a family of operators
    \(M_w(\pi)\) from \(A(M,\pi)_{\mathfrak F}\) to \(A(M_w,w\pi)_{\mathfrak F}\) is
    holomorphic if \(\lambda \mapsto (-w\lambda)\circ M_w(\pi\otimes\lambda)\circ\lambda\)
    is holomorphic with values in the fixed finite-dimensional space
    \(\mathrm{Hom}(A(M,\pi)_{\mathfrak F}, A(M_w,w\pi)_{\mathfrak F})\). Here
    \((-w\lambda)\) multiplies by \(m_{P_w}^{-w\lambda}\), for the standard parabolic
    subgroup \(P_w\) with Levi subgroup \(M_w\).

  Meromorphic families are defined in the same way, with local scalar denominators.
  IV.1.6 says that the singularities of \(E\) are carried by a set of root hyperplanes
  \(H\), with affine functions \(h_H\) vanishing on them, if near every point some product
  \(\prod_H h_H^{n(H)}\) of finitely many of them times \(E\) is holomorphic, and likewise
  for the families \(M_w\).
- **IV.1.8, Theorem (printed p.140).** On \(\mathfrak P\), \(E\) and the \(M(w,\cdot)\)
  continue to meromorphic families.
- **IV.1.9, Proposition (printed p.140).** Let \(U\) be the open subset of \(\mathfrak P\)
  where \(E\) is holomorphic.
  - (b)(i): for \(\pi \in U\), the values \(E(\phi,\pi)\) are automorphic forms.
  - (b)(ii): for \(\pi \in U\), the cuspidal projection \(E(\phi,\pi)_{\mathrm{cusp}}\)
    on \(G\) is zero if \(M \ne G\).
  - (c): for a holomorphic family \(\phi\), \((g,\pi) \mapsto E(\phi(\pi),\pi)(g)\) is
    smooth on \(G \times U\) and holomorphic in \(\pi\), and the constant terms along
    standard parabolics are given by the formula of II.1.7, continued meromorphically.
  - (d): if \(V\) is open, \(d\) is holomorphic on \(V\) and the operator family
    \(dE\) is holomorphic on \(V\), then for every holomorphic differential operator
    \(\Delta\) on \(V\) and every holomorphic family \(\phi\) on \(V\), the function
    \(\pi \mapsto \Delta(d(\pi)E(\phi(\pi),\pi))\) has the properties analogous to (b)
    and (c) on \(V\).
- **IV.1.11 (a), Proposition (printed p.141).** The singularities of \(E\) and of all
  the \(M(w,\cdot)\) on \(\mathfrak P\) are carried by a locally finite set of root
  hyperplanes.

### The argument

Write \(\varphi_\lambda\) = `parameterTwist hK π φ λ` for the section multiplied by the
height character \(m_P(\pi(\cdot))^\lambda\). The Eisenstein series \(E(\varphi,\lambda)\)
of the Library is the sum of the \(\varphi_\lambda(\sigma(\gamma)x)\) over
\(P(F)\backslash G(F)\), and \(M(w,\lambda)\varphi\) is the Library's intertwining
operator. Points of \(E\) are written \(x\).

**Normalizations.** A section \(\varphi \in \mathcal S\) satisfies
\(\varphi(hx) = \chi(h)\,m_P(\pi(h))^{\rho_P}\varphi(x)\) for \(h \in H\), where
\(m_P(\cdot)^{\rho_P}\) = `hK.heightPower (halfModulusParameter F P)`
(`coverSmoothTorusSections`). The normalized slice of I.2.17 multiplies by
\(m^{-\rho_P}\), so it removes this half-modulus factor; the isotypic labels below are
those of the normalized slices. The twisted section \(\varphi_\lambda\) is
\(m_P(\pi(\cdot))^\lambda\varphi\), which is \(\lambda\varphi\) in the notation of
II.1.1 (2). So if the heights of \(K\) are those of Mœglin and Waldspurger's compact
subgroup and \(\varphi \in A(U(\mathbb A)M(F)\backslash G)_{\pi_0}\), the Library series
\(E(\varphi,\lambda)\) is the series \(E(\lambda\varphi,\pi_0\otimes\lambda)\) of II.1.5.
The paragraph **Change of compact** removes the assumption on the heights.

**The case \(M = G\).** Then \(G\) is a split torus and \(P = G\). The sum defining the
series has one term, so the series of \(\varphi\) at \(\lambda\) is the twisted section
\(\varphi_\lambda\), for every \(\lambda\); it is not \(\varphi\) itself. Take
\(E''(\lambda) = \varphi_\lambda\). For fixed \(x\), \(\varphi_\lambda(x)\) is an entire
function of \(\lambda\). The values are smooth automorphic functions: \(\varphi\) is one,
and the height character of the torus \(G(\mathbb A_F)\) is smooth and trivial on \(G(F)\)
by the product formula. Near every parameter, \(\lambda \mapsto \varphi_\lambda\) is
holomorphic into the uniform-growth Fréchet space of the level of \(\varphi\), for a large
enough exponent. Its \(\lambda\)-derivatives are \(\varphi\) times polynomials in
\(H_G(\pi(x))\) times \(m_G(\pi(x))^\lambda\). These, and their derivatives along the Lie
algebra, have moderate growth uniformly for \(\lambda\) in a compact set. So all the
conditions hold, with local representatives holomorphic on their whole neighbourhoods.

From now on let \(M \ne G\).

**Parameters.** The parameter space is the direct sum of \(\mathfrak a^*_{G,\mathbb C}\),
spanned by the restrictions to \(M\) of rational characters of \(G\), and
\((\mathfrak a_M^G)^*_{\mathbb C}\), spanned by the roots. Write \(\lambda = \nu + \mu\)
accordingly. For \(\nu \in \mathfrak a^*_{G,\mathbb C}\), the height character is
\(m_P(g)^\nu = |\nu(g)|_{\mathbb A}\), a character of \(G(\mathbb A_F)\). It does not depend
on the compact subgroup used to define the heights, because \(|\nu(k)|_{\mathbb A} = 1\)
on compact subgroups. It is trivial on the unipotent radical, on compact subgroups, and
on \(G(F)\) by the product formula. Write \(|\nu|(x) = |\nu(\pi(x))|_{\mathbb A}\). On
\(M(\mathbb A_F)\) the heights do not depend on the compact subgroup either.

**Change of compact.** Since \(P\) is a Borel subgroup whose Levi subgroup \(M\) is a
split torus, \(G\) is split. Fix a split reductive group scheme \(\mathcal G\) over
\(\mathbb Z\) with a split maximal torus \(\mathcal T\) and a Borel subgroup
\(\mathcal B \supseteq \mathcal T\), and an isomorphism \(\mathcal G_F \cong G\) carrying
\(\mathcal B_F\) to \(P\) and \(\mathcal T_F\) to \(M\). It exists because split reductive
groups over \(F\) come from split reductive group schemes over \(\mathbb Z\), and the pairs
formed by a Borel subgroup and a maximal split torus in it are conjugate under \(G(F)\).
For a standard parabolic subgroup \(P' = M'U'\), the standard parabolic and Levi subgroup
schemes \(\mathcal P' = \mathcal M' \ltimes \mathcal U'\) of \(\mathcal G\) given by the
same simple roots have generic fibres \(P'\), \(M'\) and \(U'\).

A compact subset of \(G(\mathbb A_F)\) lies in a product \(\prod_v C_v\) of compact sets
\(C_v \subseteq G(F_v)\) with \(C_v = \mathcal G(\mathcal O_v)\) for almost all \(v\). Since
\(K\) is maximal, it is the product of its projections: \(K = \prod_v K_v\), each \(K_v\) is
a maximal compact subgroup of \(G(F_v)\), and \(K_v = \mathcal G(\mathcal O_v)\) for the
finite places \(v\) outside a finite set \(S\). Applying (i) to adeles with one
nontrivial component gives \(G(F_v) = P(F_v)K_v\) for every \(v\). The compact subgroup is
changed in two steps.

- *Archimedean places.* Let \(v\) be archimedean. The maximal compact subgroup \(K_v\) is
  the fixed-point group of a Cartan involution \(\theta_v\) of \(G(F_v)\), and
  \(P(F_v) \cap \theta_v(P(F_v))\) is the unique \(\theta_v\)-stable Levi subgroup of the
  minimal parabolic subgroup \(P(F_v)\). The Levi subgroups of \(P\) over \(F_v\) are
  conjugate under \(U(F_v)\), so this Levi subgroup is \(u_vM(F_v)u_v^{-1}\) for some
  \(u_v \in U(F_v)\). Then \(K'_v = u_v^{-1}K_vu_v\) is the fixed-point group of
  \(\theta'_v = \mathrm{Ad}(u_v^{-1})\circ\theta_v\circ\mathrm{Ad}(u_v)\). This involution
  preserves \(M(F_v)\) and acts by inversion on the group \(A_v\) of positive real points
  of its maximal \(\mathbb R\)-split torus. For a standard \(P' = M'U'\), \(M'(F_v)\) is the
  centralizer of a subgroup of \(A_v\). So \(\theta'_v\) preserves \(M'(F_v)\) and maps
  \(P'(F_v)\) to the opposite parabolic subgroup \(M'(F_v)\overline{U'}(F_v)\). If
  \(mn \in P'(F_v) \cap K'_v\) with \(m \in M'(F_v)\) and \(n \in U'(F_v)\), then
  \(n = m^{-1}\theta'_v(m)\,\theta'_v(n)\) lies in
  \(U'(F_v) \cap M'(F_v)\overline{U'}(F_v) = \{1\}\). Hence
  \(P'(F_v) \cap K'_v = M'(F_v) \cap K'_v\). This is the fixed-point group of the Cartan
  involution \(\theta'_v|_{M'}\), hence a maximal compact subgroup of \(M'(F_v)\). So
  \(K'_v\) satisfies (ii) at \(v\), and \(G(F_v) = P(F_v)K'_v\) because
  \(u_v \in P(F_v)\).

  Let \(u_\infty \in U(\mathbb A_F)\) have components \(u_v\) at the archimedean places and
  \(1\) elsewhere. Let \(K' = u_\infty^{-1}Ku_\infty\), let \(\tilde u = j_U(u_\infty)\) be
  the lift of \(u_\infty\) to \(E\), and let \(\psi(x) = \varphi(x\tilde u^{-1})\). Write
  \(\rho\) for right translation; superscripts name the compact subgroup used for the
  heights.
  - Heights: \(H_P^{K'}(g) = H_P^K(gu_\infty^{-1})\). Indeed, \(gu_\infty^{-1} = pk\) gives
    \(g = (pu_\infty)(u_\infty^{-1}ku_\infty)\), and \(H_P(pu_\infty) = H_P(p)\).
  - \(\psi\) is a section for \(\chi\), finite under the lift of \(K'_\infty\), of the
    same finite level. So it is a compact-finite section for \(K'\).
  - \(\psi^{K'}_\lambda = \rho(\tilde u^{-1})\varphi^K_\lambda\). Hence
    \(E^{K'}(\psi,\lambda) = \rho(\tilde u^{-1})E^K(\varphi,\lambda)\) wherever the series
    converge, and \(M^{K'}(w,\lambda)\psi = \rho(\tilde u^{-1})M^K(w,\lambda)\varphi\) for
    the operators with target \(P\).
  - \(\rho(\tilde u^{\pm1})\) maps each uniform-growth Fréchet space isomorphically onto
    itself. Indeed, \(\|gu_\infty^{\pm1}\|\) is bounded above and below by constant
    multiples of \(\|g\|\), and \(\rho(\tilde u)\) turns derivatives along \(X\) into
    derivatives along \(\mathrm{Ad}(\tilde u)X\). It also preserves smooth automorphic
    functions and moves the points of evaluation by \(\tilde u^{\pm1}\).

  So \(\rho(\tilde u^{-1})E'\) is a continuation of the same kind for \(\psi\). The
  hypothesis on the operators with target \(P\) holds for \(\psi\) with the same \(D\). A
  continuation \(E''_\psi\) for \(\psi\) with the properties of the conclusion gives the
  continuation \(E'' = \rho(\tilde u)E''_\psi\) for \(\varphi\). The argument below uses
  only the operators with target \(P\): since \(M = M_0\) is a maximal split torus,
  \(P\) is the only standard parabolic subgroup whose Levi subgroup is conjugate to
  \(M\). Replacing \(\varphi\) by \(\psi\) and \(K\) by \(K'\), we assume from now on that
  \(K_v\) satisfies (ii) at every archimedean place.
- *Finite places.* Let \(K^\natural = K_\infty \times \prod_{v<\infty}\mathcal G(\mathcal
  O_v)\). For finite \(v\):
  - \(\mathcal G(\mathcal O_v)\) is the group of integral points of a smooth group scheme
    with reductive reduction, hence a hyperspecial subgroup of \(G(F_v)\), and in
    particular a maximal compact subgroup (Tits, 3.8.1 and 3.8.2).
  - \(G(F_v) = P(F_v)\mathcal G(\mathcal O_v)\). Since \(\mathcal G/\mathcal B\) is
    proper, \((\mathcal G/\mathcal B)(F_v) = (\mathcal G/\mathcal B)(\mathcal O_v)\), and
    \(G(F_v)/P(F_v)\) is \((\mathcal G/\mathcal B)(F_v)\). It remains to see that
    \(\mathcal G(\mathcal O_v) \to (\mathcal G/\mathcal B)(\mathcal O_v)\) is onto. Let
    \(x \in (\mathcal G/\mathcal B)(\mathcal O_v)\). The fibre of
    \(\mathcal G \to \mathcal G/\mathcal B\) over \(x\) is a torsor \(\mathcal X\) under
    \(\mathcal B_{\mathcal O_v}\), smooth over \(\mathcal O_v\). Its special fibre is a
    torsor under the connected smooth group \(\mathcal B_{k_v}\) over the finite residue
    field \(k_v\), so it has a \(k_v\)-point by Lang's theorem. Since \(\mathcal O_v\) is
    complete and \(\mathcal X\) is smooth, Hensel's lemma lifts this point to
    \(\mathcal X(\mathcal O_v)\), which gives an element of \(\mathcal G(\mathcal O_v)\)
    over \(x\).
  - For a standard \(P'\), \(\mathcal P'\) is closed in \(\mathcal G\) and flat, so
    \(P'(F_v) \cap \mathcal G(\mathcal O_v) = \mathcal P'(\mathcal O_v) =
    \mathcal M'(\mathcal O_v)\mathcal U'(\mathcal O_v)\). Moreover
    \(\mathcal M'(\mathcal O_v)\) is hyperspecial, hence maximal compact, in \(M'(F_v)\).

  Together with the archimedean places, \(K^\natural\) is a maximal compact subgroup of
  \(G(\mathbb A_F)\) with (i) and (ii).

  \(K\) and \(K^\natural\) have the same archimedean component. At the finite places,
  finiteness under a compact open subgroup means invariance under an open subgroup. So the
  compact-finite sections, the automorphic forms and the uniform-growth spaces are the same
  for \(K\) and for \(K^\natural\). Only the heights differ. Let
  \(h(g) = H_P^K(g) - H_P^{K^\natural}(g)\) for \(g \in G(\mathbb A_F)\).
  - \(h(pg) = h(g)\) for \(p \in P(\mathbb A_F)\), and
    \(h(g) = \sum_{v \in S}\big(H_P^{K_v}(g_v) - H_P^{\mathcal G(\mathcal O_v)}(g_v)\big)\)
    depends only on the components of \(g\) at \(S\).
  - For finite \(v\), the Iwasawa height \(H_P^{K_v}\) is continuous, because
    \(P(F_v) \times K_v \to G(F_v)\) is a proper surjection. It takes values in the
    discrete group \(\log q_v\cdot\mathrm{Hom}(X^*(M),\mathbb Z)\). So \(h\) is locally
    constant. Since \(G(\mathbb A_F) = P(\mathbb A_F)K^\natural\) with \(K^\natural\)
    compact, \(h\) takes finitely many values \(h_1,\dots,h_s \in \mathfrak a_M\). It takes
    them on sets \(c_1,\dots,c_s\) that are left \(P(\mathbb A_F)\)-invariant and right
    invariant under \(G(F_\infty)\) and under an open compact subgroup of
    \(G(\mathbb A_{F,f})\).
  - \(\langle\nu,h\rangle = 0\) for \(\nu \in \mathfrak a^*_{G,\mathbb C}\) (**Parameters**).

  Let \(\mathbf 1_j\) be the indicator function of \(\pi^{-1}(c_j)\), and let
  \(\varphi_{(j)} = \mathbf 1_j\varphi\). Each \(\varphi_{(j)}\) is again a compact-finite
  section for \(\chi\), and \(\varphi = \sum_j\varphi_{(j)}\). For \(\lambda = \nu+\mu\),
  \[
    \varphi^K_\lambda = |\nu|\cdot\mu\Phi(\mu), \qquad
    \Phi(\mu) = \sum_j e^{\langle\mu,h_j\rangle}\varphi_{(j)},
  \]
  where \(\mu\Phi(\mu) = m_P^{\mu}\,\Phi(\mu)\) is formed with the heights of
  \(K^\natural\). So the Library series of \(\varphi\) is \(|\nu|\) times the series of the
  family \(\mu\Phi(\mu)\) for \(K^\natural\), and \(\Phi\) is a holomorphic family of
  sections in the finite-dimensional span of the \(\varphi_{(j)}\) (IV.1.3). The results
  of Mœglin and Waldspurger are applied with \(K^\natural\) from now on.

**Isotypic components.** Let \(\theta\) be one of the \(\varphi_{(j)}\). For
\(g \in E\), let \(f_g(m) = m^{-\rho_P}\theta(mg)\) for \(m \in \widetilde M\), the
normalized slice of I.2.17.
- \(f_g\) is left invariant under the lift of \(M(F)\): that lift lies in \(H\), and
  \(\chi\) and the half-modulus are trivial on it, the latter by the product formula. The
  lift of the connected split component \(A_M\) is central in \(\widetilde M\), so it lies
  in the maximal abelian subgroup \(H\). It acts on \(f_g\) by the character \(\chi\),
  because the factor \(m^{-\rho_P}\) cancels the half-modulus in the transformation law
  of \(\theta\).
- \(f_{umg} = m^{\rho_P}\rho(m)f_g\) for \(u\) in the lift of \(U(\mathbb A_F)\) and
  \(m \in \widetilde M\).
- For \(k\) in the preimage of \(K^\natural\), \(f_k\) is the normalized slice of the
  right translate \(\rho(k)\theta\). These translates span a finite-dimensional space,
  because \(\theta\) is finite under \(K_\infty\) and invariant under an open subgroup at
  the finite places. So, as in the proof of I.2.17, the \(f_k\) lie in a
  finite-dimensional space \(V_\theta\) of automorphic forms on \(\widetilde M\), which are
  cuspidal because \(M\) is a torus: \(M\) has no proper parabolic subgroup, so I.2.18
  imposes no condition.

The cuspidal automorphic forms on \(\widetilde M\) on which the lift of \(A_M\) acts by
\(\chi\) form the direct sum of their isotypic components. These components consist of
the vectors in the isotypic components of \(L^2\) of the compact quotient that are smooth
and finite under the maximal compact subgroup of \(\widetilde M\) and under the centre
\(\mathfrak Z\) of the enveloping algebra, after \(\chi\) is twisted to be unitary on
\(A_M\). So the projections
\(\mathrm{proj}_{\varpi}\) onto them commute with right translations by \(\widetilde M\).
A finite-dimensional space meets only finitely many classes. Let
\(\pi_1,\dots,\pi_r\) be the classes that occur in the \(V_\theta\), for all \(j\), and
set \(\theta_i(g) = (\mathrm{proj}_{\pi_i}f_g)(1)\).
- \(\sum_i\theta_i = \theta\). Indeed, for \(g = umk\), \(f_g = m^{\rho_P}\rho(m)f_k\)
  lies in the sum of the components of \(\pi_1,\dots,\pi_r\).
- \(m^{-\rho_P}\theta_i(mg) = (\mathrm{proj}_{\pi_i}f_g)(m)\), by the second point and
  the equivariance of \(\mathrm{proj}_{\pi_i}\). So the normalized slices of \(\theta_i\)
  are the \(\pi_i\)-components of those of \(\theta\). Also \(\theta_i\) is left invariant
  under the lift of \(U(\mathbb A_F)\).
- \(\theta \mapsto \theta_i\) commutes with right translations by \(E\). So \(\theta_i\) is
  finite under \(K_\infty\) and of the same finite level. It is smooth, since
  \(k \mapsto f_k\) is smooth with values in \(V_\theta\).

By I.2.17, \(\theta_i \in A(U(\mathbb A)M(F)\backslash G)_{\pi_i}\) (II.1.1), for the
compact subgroup \(K^\natural\). Write \(\varphi_{(j),i}\) for the components of
\(\varphi_{(j)}\), and
\[
  \Phi_i(\mu) = \sum_j e^{\langle\mu,h_j\rangle}\varphi_{(j),i}, \qquad
  \Phi = \sum_i\Phi_i.
\]
Each \(\Phi_i\) is a holomorphic family of sections with values in a fixed
finite-dimensional subspace of \(A(M,\pi_i)_{\mathfrak F}\) (IV.1.3), for a finite set
\(\mathfrak F\) of \(K^\natural\)-types. Let \((M,\mathfrak P_i)\) be the cuspidal datum of
\(\pi_i\).

**The central twist.** In the domain of absolute convergence the series and integrals
can be compared term by term:

- \(E(\varphi,\nu+\mu)(x) = |\nu|(x)\sum_i E(\mu\Phi_i(\mu),\pi_i\otimes\mu)(x)\);
- \(M(w,\nu+\mu)\varphi(x) = m_P(\pi(x))^{-w\mu}\sum_i
  M(w,\pi_i\otimes\mu)\big(\mu\Phi_i(\mu)\big)(x)\), with the height \(m_P\) of \(K\).
  It does not depend on \(\nu\), because \(w\nu = \nu\) and the target height factor
  \(m_P^{-w\lambda}\) contains \(m_P^{-\nu} = |\nu|^{-1}\).

Here \(\mu \mapsto \pi_i\otimes\mu\) is the map from \((\mathfrak a_M^G)^*_{\mathbb C}\)
onto \(\mathfrak P_i\) given by the unramified characters \(m \mapsto m^\mu\). Let
\(\widetilde E^0(\mu) = \sum_i E(\mu\Phi_i(\mu),\pi_i\otimes\mu)\), the sum of the
continuations of IV.1.8 evaluated on the holomorphic families \(\Phi_i\) (IV.1.9 (c)), and
\(\widetilde E(\nu+\mu) = |\nu|\,\widetilde E^0(\mu)\). For each \(x\),
\(\lambda \mapsto \widetilde E(\lambda)(x)\) is meromorphic on the parameter space and
equals the series in the domain of convergence. The singularities of the full family are
thus those of the slice family \(\widetilde E^0\), which concerns finitely many cuspidal
data, each with a fixed central character, as in IV.1. In the same way the continuation
of \(M(w,\cdot)\varphi\) is \(m_P^{-w\mu}\) times the sum of the continuations of IV.1.8
evaluated on the \(\mu\Phi_i(\mu)\). It does not depend on \(\nu\).

The form \(B\) in `IsRegularParameter` is induced from the Weyl-invariant form of the
maximal split torus, here \(M\). So \(B(\nu,\alpha) = 0\) for
\(\nu \in \mathfrak a^*_{G,\mathbb C}\) and the roots \(\alpha\), and regularity is a
condition on \(\mu\). For \(R_0'\) large, the \(R_0'\)-regular parameters lie in the
domain of convergence of II.1.5.

**Germs.** Evaluation at a point \(x\) is continuous on the uniform-growth Fréchet spaces
(`CentralCoverUniformGrowthFrechetInstances`). So, in a linear coordinate system, each
local Fréchet witness \(f_0\) of \(E'\) gives a scalar meromorphic function. That function
equals \(E'(\cdot)(x)\) on the regular set of \(f_0\). Two witnesses at overlapping places
therefore agree on the intersection of their regular sets, which is open and dense where
both are defined. So they have the same meromorphic germ at every point of the overlap.

Consider the set of points at which this germ agrees with the germ of
\(\widetilde E(\cdot)(x)\).
- It is open.
- It is closed: if \(h_1/g_1\) and \(h_2/g_2\) are local quotient presentations on a
  connected open set and \(h_1g_2 - h_2g_1\) vanishes on a nonempty open subset, it
  vanishes on the whole set.
- It contains the points of the domain of convergence, where both functions agree with
  the series on dense open sets.

The parameter space is connected, so the germs agree everywhere.

The same argument applies to the continuation \(M_c\varphi\) of each \(M(w,\cdot)\varphi\)
in the hypothesis: at every point its germ is that of the continuation of IV.1.8. The
evaluations of \(M_c\varphi\) are holomorphic on \(D\). So the continuation of IV.1.8
extends holomorphically across \(D\), and its values there are those of \(M_c\varphi\).

This is an agreement of germs only. \(E'\) itself equals a witness only on that witness's
regular set. Elsewhere it may differ from \(\widetilde E\), for instance at a point of
\(D\) that every regular set omits. The argument below therefore never evaluates \(E'\).
It builds the continuation \(E''\) of the conclusion from \(\widetilde E\).

**Step 1: a common denominator.** Fix \(\lambda_1 = \nu_1 + \mu_1 \in D\) and work on the
slice \(\nu = \nu_1\). Since \(D\) is open, \(\nu_1 + \mu \in D\) for \(\mu\) near
\(\mu_1\). There the continuations of the \(M(w,\mu)\varphi = M(w,\nu_1+\mu)\varphi\) are
holomorphic. Apply IV.1.11 (a) and IV.1.6 to each \(\mathfrak P_i\). They give:
- a connected neighbourhood \(W\) of \(\mu_1\) with \(\nu_1 + W \subseteq D\);
- finitely many root hyperplanes \(Y_j = \{y_j = 0\}\) meeting \(W\);
- an integer \(N\) such that, with \(d = \prod_j y_j^N\), the operator families
  \(\mu \mapsto d(\mu)E(\pi_i\otimes\mu)\) are holomorphic on \(W\).

By IV.1.9 (c) and (d) with \(\Delta = 1\) and the holomorphic families \(\Phi_i\), the
function
\(F(\mu,x) = d(\mu)\widetilde E^0(\mu)(x)\) is smooth in \((\mu,x)\) and holomorphic in
\(\mu\).

**Step 2: no pole along a hyperplane.** Suppose that, for some \(x\), \(F(\cdot,x)/d\) is
not holomorphic at some point of some \(Y_j\) that lies on no other \(Y_i\). The points of
\(Y_j\) off the other \(Y_i\) at which this happens form an open subset of \(Y_j\). So we
can take such a point \(\mu_0\) that lies on no other root hyperplane carrying
singularities of the following families:
- the untwisted operator families \((-w\mu)\circ M(w,\pi_i\otimes\mu)\circ\mu\) of IV.1.4;
- the Eisenstein series of the Levi subgroups \(\widetilde M'\) used below, for the
  cuspidal data of \(w\pi_i\) and the finite sets \(\mathfrak F'\) of types defined
  there, composed with the linear maps \(\mu \mapsto \mu'\) defined there (IV.1.11 (a)
  and IV.1.6, applied to \(G\) and to the \(\widetilde M'\)).

Near \(\mu_0\) these families then have singularities only along \(Y_j\), and there is
\(N'\) such that \(y_j^{N'}\) times each of them is holomorphic near \(\mu_0\) (IV.1.6).
Enlarging \(N\), we may assume \(N \ge 2N'\). Near \(\mu_0\), take linear coordinates
\((y,\mu'')\) with \(y = y_j\); then \(d\) is a unit \(u\) times \(y^N\). Expand
\(F(\cdot,x) = \sum_m a_m(\mu'',x)\,y^m\), and let \(m_0\) be the least \(m\) such that
\(a_m(\cdot,x) \ne 0\) for some \(x\). The assumption gives \(m_0 < N\). Let
\(\Delta = \partial^{m_0}/\partial y^{m_0}\). At a point \(\mu_0'\) of \(Y_j\) near
\(\mu_0\), \(\Delta F(\cdot,x)(\mu_0') = m_0!\,a_{m_0}(\mu_0'',x)\). Choose \(\mu_0'\) so
that this is nonzero for some \(x\). By IV.1.9 (d) for each \(\mathfrak P_i\), the
function \(f_0 = \Delta(d\widetilde E^0)|_{\mu=\mu_0'}\) is a nonzero automorphic form.

The cuspidal components of I.3.4 are reached from the cuspidal projections of IV.1.9
(b)(ii) as follows. Let \(H\) be \(G\) or a standard Levi subgroup, \(\widetilde H\) its
inverse image, and \(F\) an automorphic form on \(\widetilde H\), left invariant under
the lift of \(H(F)\), with a central character \(\xi\) on \(Z_H\) and zero cuspidal
projection (I.2.18). Then the cuspidal component of \(F\) along \(H\) itself is zero. For
a cuspidal form \(\phi_0\) on \(\widetilde H\) and \(b\) as in I.3.4, integrate first over
\(Z_H(F)\backslash Z_H\). By the decomposition I.3.3 (1) of \(\phi_0\) into
polynomial-exponential functions of \(H_H\) times cuspidal forms with central
characters, this integral turns \(b(m_H)\phi_0\) into a sum of unramified twists of
cuspidal forms, a cuspidal automorphic form with central character
\(\bar\xi^{-1}\). By I.2.18 (1), the pairing of \(F\) with such a form equals that of
\(F_{\mathrm{cusp}} = 0\). The same holds for a finite sum of such \(F\) with different
central characters.

The cuspidal components of \(f_0\) are as follows.

- On \(G\): zero, by the analogue of (b)(ii) for each \(i\) and the preceding paragraph,
  since the \(i\)-th term has the central character of \(\mathfrak P_i\) on \(Z_G\).
- Along \(P\): by the analogue of (c), II.1.7 (i) and **The central twist**, the
  constant term of \(f_0\) along \(P\) is the value at \(\mu_0'\) of
  \(\Delta\big(u\,y^N \sum_w m_P(\pi(x))^{w\mu}\,M(w,\mu)\varphi(x)\big)\), with the
  continued Library operators and the height \(m_P\) of \(K\). The sum is holomorphic near
  \(\mu_0'\), because \(\nu_1 + \mu_0' \in D\) (Germs and Step 1). Since \(N > m_0\), every
  term of the derivative still contains a factor \(y\), so the value is zero. Thus the
  constant term of \(f_0\) along \(P\) vanishes, and hence so does the cuspidal component
  along \(P\), which is defined by pairing that constant term with \(C_0\) (I.3.4).
- Along a proper standard parabolic \(P' = M'U'\) with \(M' \ne M\), so that \(M'\) is
  not conjugate to \(M\). By the analogue of (c) and II.1.7 (ii), applied with
  \(\pi = \pi_i\otimes\mu\) and \(\phi_\pi = \mu\Phi_i(\mu)\), the constant term of
  \(f_0\) along \(P'\) is the value at \(\mu_0'\) of
  \[
    \Delta\Big(d \sum_i \sum_{w \in W(M,M')} E^{M'}\big(M(w,\pi_i\otimes\mu)(\mu\Phi_i(\mu)),\
    w\pi_i\otimes w\mu\big)\Big).
  \]
  Here \(w(\pi_i\otimes\mu) = w\pi_i\otimes w\mu\), and, since \(M_w = M\) and
  \(P_w = P\), \(E^{M'}\) sums over \((M'(F)\cap P(F))\backslash M'(F)\), for the Borel
  subgroup \(M' \cap P\) of \(M'\). Four points lead to IV.1.9 for \(\widetilde M'\).
  - *Section family.* By II.1.6 (i), \(M(w,\pi_i\otimes\mu)(\mu\Phi_i(\mu))\) has the
    varying isotype \(w\pi_i\otimes w\mu\). By IV.1.8 and IV.1.4, the untwisted operators
    \(M^u_{i,w}(\mu) = (-w\mu)\circ M(w,\pi_i\otimes\mu)\circ\mu\) form a meromorphic family
    with values in the fixed finite-dimensional space
    \(\mathrm{Hom}(A(M,\pi_i)_{\mathfrak F}, A(M,w\pi_i)_{\mathfrak F})\). So
    \(\Phi^u_{i,w}(\mu) = M^u_{i,w}(\mu)\Phi_i(\mu)\) is a meromorphic family with values in
    the fixed space \(A(M,w\pi_i)_{\mathfrak F}\), and
    \[
      M(w,\pi_i\otimes\mu)(\mu\Phi_i(\mu)) = m_P^{w\mu}\,\Phi^u_{i,w}(\mu).
    \]
    Near \(\mu_0'\), \(y^{N'}\Phi^u_{i,w}(\mu) = \sum_l c_{il}(\mu)\psi_{il}\) for a basis
    \(\psi_{il}\) of \(A(M,w\pi_i)_{\mathfrak F}\) and holomorphic coefficients
    \(c_{il}\) (the dependence on \(w\) is not written).
  - *Normalized slices on \(M'\).* For \(\psi \in A(M,w\pi_i)_{\mathfrak F}\) and \(k\) in
    the inverse image of \(K^\natural\), let
    \(\psi_k(m') = m'^{-\rho_{P'}}\psi(m'k)\) for \(m' \in \widetilde M'\), where
    \(m'^{\rho_{P'}} = m_{P'}(m')^{\rho_{P'}} = \delta_{P'}(m')^{1/2}\). This is the
    slice of I.2.17 for \(P'\).
    - *Isotype.* The roots of \(M\) in \(\mathrm{Lie}\,U\) are those in
      \(\mathrm{Lie}\,U'\) together with the positive roots of \(M'\). So
      \(\rho_P = \rho_{P'} + \rho^{M'}\), with \(\rho^{M'}\) the half-sum of the positive
      roots of \(M'\); that is, \(\delta_P = \delta_{P'}\,\delta_{M'\cap P}\) on
      \(\widetilde M\). The height \(m_{P'}\) is trivial on \(K^\natural\). Hence, for
      \(m \in \widetilde M\) and \(k'\) in the inverse image of
      \(K^\natural \cap M'(\mathbb A_F)\),
      \(m^{-\rho^{M'}}\psi_k(mk') = m^{-\rho_P}\psi(mk'k)\), the slice of \(\psi\) at
      \(k'k\) for \(P\). It lies in the \(w\pi_i\)-isotypic part. So \(\psi_k\) lies in
      the space \(A^{M'}(M,w\pi_i)\) of II.1.1 for \(\widetilde M'\), its Borel subgroup
      \(M' \cap P\) and its compact subgroup \(K^\natural \cap M'(\mathbb A_F)\). This
      compact subgroup satisfies I.1.4 for \(M'\) (Mathematical origin).
    - *Types.* For \(k'\) as above, \(\rho(k')\psi_k = (\rho(k'k)\psi)_1\), and
      \(\psi \mapsto \psi_1\) commutes with right translation by
      \(K^\natural \cap M'(\mathbb A_F)\). The right \(K^\natural\)-translates of the
      \(\psi_{il}\) span a finite-dimensional space of forms with types in
      \(\mathfrak F\). So all the \(\psi_{il,k}\) lie in \(A^{M'}(M,w\pi_i)_{\mathfrak F'}\),
      where \(\mathfrak F'\) is the finite set of types of
      \(K^\natural \cap M'(\mathbb A_F)\) in the restrictions of the types in
      \(\mathfrak F\), together with their contragredients. This space is
      finite-dimensional (IV.1.1 for \(\widetilde M'\)).
    - *Central character.* For \(z\) in the centre \(Z_{M'}\) of \(\widetilde M'\),
      which lies in \(\widetilde M\),
      \(\rho^{M'}\) vanishes on \(H_M(z)\). So \(\psi_k(zm') = \omega(z)\psi_k(m')\), with
      \(\omega\) the central character of \(w\pi_i\) on \(Z_{M'}\).
  - *Central twist on \(M'\).* Write \(w\mu = \nu' + \mu'\), with \(\nu'\) in the span of
    the restrictions of rational characters of \(M'\) and \(\mu'\) in
    \((\mathfrak a_M^{M'})^*_{\mathbb C}\). The map \(\mu \mapsto (\nu',\mu')\) is linear.
    On \(G\), \(m_P^{\nu'} = m_{P'}^{\nu'}\). For \(m' \in \widetilde M'\),
    \(m_P(m'k)^{\mu'} = m_{M'\cap P}(m')^{\mu'}\), the height of \(\widetilde M'\) for
    \(K^\natural \cap M'(\mathbb A_F)\), because an Iwasawa decomposition of \(m'\) in
    \(\widetilde M'\) for \(M' \cap P\) is an Iwasawa decomposition of \(m'k\) for \(P\).
    The function \(m_{P'}^{\rho_{P'}+\nu'}\) is left invariant under the lift of
    \(M'(F)\), by the product formula. So, in the domain of convergence, for every
    \(\psi \in A(M,w\pi_i)_{\mathfrak F}\),
    \[
      E^{M'}\big(m_P^{w\mu}\psi,\ w\pi_i\otimes w\mu\big)(m'k) =
      m_{P'}(m'k)^{\rho_{P'}+\nu'}\,E_{M'}\big(\mu'\psi_k,\ w\pi_i\otimes\mu'\big)(m').
    \]
    Here \(E_{M'}\) is the Eisenstein series of II.1.5 for the group \(\widetilde M'\),
    and \(\mu'\psi_k = m_{M'\cap P}^{\mu'}\psi_k\). The fixed factor
    \(m_{P'}^{\rho_{P'}}\) comes from the normalization of the slice, and the varying
    factor \(m_{P'}^{\nu'}\) from the central part of \(w\mu\). The characters
    \(m \mapsto m^{\mu'}\) are trivial on \(Z_{M'}\). So the orbit of \(w\pi_i\) under
    \((\mathfrak a_M^{M'})^*_{\mathbb C}\) is one cuspidal datum of \(\widetilde M'\),
    with the fixed central character \(\omega\), and IV.1 for \(\widetilde M'\) and
    \(\mathfrak F'\) applies to \(\mu' \mapsto E_{M'}(\mu'\psi_k, w\pi_i\otimes\mu')\).
    Both sides continue meromorphically in \(\mu\) (IV.1.8 for \(\widetilde M'\) on the
    right), so the identity also holds for the continuations in the continued formula
    of (c).
  - *Expansion.* By the choice of \(\mu_0\), a singular hyperplane of
    \(\mu' \mapsto E_{M'}(\cdot, w\pi_i\otimes\mu')\) on
    \(A^{M'}(M,w\pi_i)_{\mathfrak F'}\) through the image of \(\mu_0'\) pulls back to
    \(Y_j\). It is the zero set of an affine function \(y'\) with \(y = a\,y'(\mu')\) for
    a constant \(a \ne 0\), and \(y'^{N'}E_{M'}(\cdot, w\pi_i\otimes\mu')\) is
    holomorphic near the image of \(\mu_0'\). Then
    \[
      d\cdot E_{M'}\big(\mu'\Phi^u_{i,w}(\mu)_k, w\pi_i\otimes\mu'\big) =
      u\,y^{N-2N'}a^{N'}\sum_l c_{il}(\mu)\,y'^{N'}E_{M'}(\mu'\psi_{il,k},
      w\pi_i\otimes\mu').
    \]
    If there is no such hyperplane, \(E_{M'}(\cdot, w\pi_i\otimes\mu')\) is holomorphic
    there, and the unused power of \(y\) stays in the scalar factor:
    \(d\cdot E_{M'}(\mu'\Phi^u_{i,w}(\mu)_k, w\pi_i\otimes\mu') = u\,y^{N-N'}\sum_l
    c_{il}(\mu)\,E_{M'}(\mu'\psi_{il,k}, w\pi_i\otimes\mu')\).

  So the constant term of \(f_0\) along \(P'\) is
  \((f_0)_{P'}(m'k) = m_{P'}(m'k)^{\rho_{P'}}F_k(m')\), where \(F_k(m')\) is the value
  at \(\mu_0'\) of
  \(\Delta\big(\sum_{i,w} m_{P'}(m')^{\nu'}\,d\cdot E_{M'}(\mu'\Phi^u_{i,w}(\mu)_k,
  w\pi_i\otimes\mu')(m')\big)\); the fixed factor does not depend on \(\mu\). By
  Leibniz's rule and the chain rule, \(F_k\) is a finite sum of products of three
  factors:
  - derivatives at \(\mu_0'\) of the holomorphic scalars \(u\,y^{N-2N'}a^{N'}c_{il}\),
    or \(u\,y^{N-N'}c_{il}\);
  - \(\nu'\)-derivatives of \(m_{P'}(m')^{\nu'}\), which are polynomials in
    \(H_{P'}(m')\) times \(m_{P'}(m')^{\nu'}\), smooth functions of \(H_{M'}(m')\);
  - constant-coefficient derivatives in \(\mu'\) of
    \(d'(\mu')E_{M'}(\mu'\psi_{il,k}, w\pi_i\otimes\mu')\) at the image of \(\mu_0'\),
    with \(d' = y'^{N'}\) or \(d' = 1\).

  By IV.1.9 (d) for \(\widetilde M'\), with the holomorphic \(d'\) and the constant
  families \(\psi_{il,k}\), each last factor \(G\) is an automorphic form on
  \(\widetilde M'\) with central character \(\omega\) and zero cuspidal projection.
  This is the analogue of (b)(ii) for \(\widetilde M'\), and it applies because
  \(M \ne M'\). By the paragraph on cuspidal components, \(G\) has zero cuspidal
  component along \(\widetilde M'\). Multiplying \(G\) by a smooth function \(c\) of
  \(H_{M'}\) keeps this, because \(\bar c\,b\) is again smooth with compact support on
  \(M'^1\backslash M'\). So every \(F_k\) has zero cuspidal component along
  \(\widetilde M'\).

  Now let \(\phi_0\) be a cuspidal form on \(U'(\mathbb A)M'(F)\backslash G\) and \(b\)
  as in I.3.4. Its slices \(\phi_{0,k}(m') = m'^{-\rho_{P'}}\phi_0(m'k)\) are cuspidal
  forms on \(\widetilde M'\) (I.2.17 and I.2.18). Indeed, the standard parabolic
  subgroups of \(M'\) are the \(Q \cap M'\) with \(Q\) standard and \(P_0 \subseteq Q
  \subseteq P'\), and the proper ones are those with \(Q \ne P'\), \(Q = P_0\) included.
  The constant term of \(\phi_{0,k}\) along \(Q \cap M'\) is the slice at \(k\) of the
  constant term of \(\phi_0\) along \(Q\), which vanishes by I.2.18 for every
  \(Q\) with \(P_0 \subseteq Q \subsetneq P'\). Let \(\widetilde K\) be the inverse image
  of \(K^\natural\). By the integration formula of I.1.13 (printed p.18), in the
  Iwasawa decomposition \(g = um'k\) with \(k \in \widetilde K\),
  \(dg = \delta_{P'}(m')^{-1}\,du\,dm'\,dk\). Since \(\rho_{P'}\) is real, the factors
  \(m'^{\rho_{P'}}\) cancel:
  \[
    \int_{U'(\mathbb A)M'(F)\backslash G}\overline{(f_0)_{P'}(g)}\,b(m_{P'}(g))\phi_0(g)\,dg
    = \int_{\widetilde K}\int_{M'(F)\backslash\widetilde M'}\overline{F_k(m')}\,b(m_{P'}(m'))\,
    \phi_{0,k}(m')\,dm'\,dk = 0.
  \]
  The inner integral vanishes for every \(k\), because \(m_{P'}(m') = m_{M'}(m')\) on
  \(\widetilde M'\) and \(F_k\) has zero cuspidal component along \(\widetilde M'\). So the
  cuspidal component of \(f_0\) along \(P'\) is zero.

By I.3.4, \(f_0\) vanishes almost everywhere, and hence everywhere, since it is
continuous. This is a contradiction. So for every \(x\), \(F(\cdot,x)/d\) is holomorphic
on \(W\) off the pairwise intersections \(Y_i \cap Y_j\). These form an analytic set of
codimension two, so \(F(\cdot,x)/d\) extends holomorphically to \(W\) (Hartogs). Hence
\(\widetilde E(\nu+\mu)(x) = |\nu|(x)\,\widetilde E^0(\mu)(x)\) extends holomorphically to
the neighbourhood \(\mathfrak a^*_{G,\mathbb C} + W\) of \(\lambda_1\). As \(\lambda_1 \in D\)
was arbitrary, every \(\widetilde E(\cdot)(x)\) extends holomorphically to \(D\). For
\(\lambda \in D\), let \(E''(\lambda)(x)\) be the value of this extension. For
\(\lambda \notin D\), let \(E''(\lambda)\) be the series.

**Step 3: automorphic values.** Let \(\lambda_0 = \nu_0 + \mu_0 \in D\), and apply Step 1
at \(\lambda_0\). Choose a direction \(v\) in the slice along which every \(y_j\) vanishing
at \(\mu_0\) has nonzero derivative. Let \(m\) be the order of vanishing of
\(t \mapsto d(\mu_0 + tv)\) at \(0\), with leading coefficient \(c_v \ne 0\), and let
\(\Delta' = \partial_v^m\). For every \(x\), Step 2 gives
\(\Delta'F(\cdot,x)(\mu_0) = m!\,c_v\,|\nu_0|(x)^{-1}E''(\lambda_0)(x)\). By IV.1.9 (d),
\(\Delta'(d\widetilde E^0)|_{\mu_0}\) is an automorphic form. The character \(|\nu_0|\) is
smooth, right \(K\)-invariant, trivial on \(G(F)\), and an eigenfunction of the centre of
the enveloping algebra. So \(E''(\lambda_0)\) is an automorphic form, and in particular a
smooth automorphic function.

**Step 4: Fréchet-valued representatives.** Take a linear coordinate system \(e\) and any
point \(s_0\), which need not map into \(D\). The hypothesis on \(E'\) gives:
- an open \(W \ni s_0\), an exponent and a level;
- a map \(f_0\) from \(W\) to the uniform-growth Fréchet space, meromorphic with some
  regular set \(D_0\).

Let \(D' = \{s \in W : e(s) \in D\}\), which is open and dense in \(W\).

- *\(f_0\) extends holomorphically near each \(s \in D'\).* Near \(s\), \(gf_0 = h\) on
  \(D_0\), with \(g\) scalar and \(g \not\equiv 0\). Choose coordinates in which \(g\) is
  a unit times a Weierstrass polynomial, and divide \(h\) by it, with coefficients in the
  Fréchet space. The evaluation at \(x\) of the remainder is the remainder of the
  evaluation of \(h\). The evaluation of \(h/g\) at \(x\) has the germ of
  \(\widetilde E(\cdot)(x)\) (Germs), which is holomorphic at \(e(s)\) (Step 2). So these
  remainders vanish. Evaluations separate the functions in the space, so the remainder is
  zero and \(h/g\) is holomorphic near \(s\).
- *The representative.* Let \(f(s)\) be the value of this extension for \(s \in D'\), and
  let \(f(s) = f_0(s)\) for \(s \notin D'\). Then \(f\) is holomorphic on \(D'\). At every
  point of \(W\), inside or outside \(D'\), the local presentations \((g,h)\) of \(f_0\)
  serve for \(f\). Indeed, for a continuous linear form \(\ell\), \(\ell(gf)\) and
  \(\ell(h)\) are holomorphic on \(D'\) near the point and agree on the dense subset
  where \(f = f_0\) on \(D_0\). Continuous linear forms separate points. So \(f\) is
  meromorphic on \(W\) with regular set \(D'\).
- *Values.* For \(s \in D'\), the evaluations at \(x\) of \(f(s)\) and of
  \(E''(e(s))\) are both holomorphic near \(s\) and have the germ of
  \(\widetilde E(\cdot)(x)\). So they agree near \(s\), and in particular at \(s\).

**Conclusion.** \(E''\) satisfies `IsCoverSmoothEisensteinContinuationOn` with domain
\(D\):
- \(E''\) equals the series at the \(R_0'\)-regular parameters. On \(D\) this holds
  because \(\widetilde E(\cdot)(x)\) is holomorphic there and equals the series in the
  domain of convergence; off \(D\) it holds by definition.
- For each \(x\), \(\lambda \mapsto E''(\lambda)(x)\) is holomorphic on \(D\). It is
  meromorphic in every linear coordinate system, with the local presentations of
  \(\widetilde E(\cdot)(x)\), which agree with \(E''\) on \(D\) by continuity.
- The values on \(D\) are smooth automorphic functions (Step 3).
- The local Fréchet representatives are those of Step 4.

By **Change of compact**, \(\rho(\tilde u)E''\) is then a continuation with these
properties for the original section and compact subgroup.

The hypothesis on the intertwining operators is asked for every Weyl conjugation and every
conjugate character, with values in the induced space. This is more than the argument uses,
which makes the criterion weaker as a statement. The argument uses only the operators with
target \(P\), for the Weyl elements of II.1.7 (i) and the conjugate characters; they are
among those quantified.

## The level-uniform location of the singularities

`CoverTorusIntertwiningSingularitiesFor F G E π σ` concerns one covering datum. Fix:

- a parabolic \(P\) with split torus Levi;
- a lift \(\iota_U\) of the adelic points of its unipotent radical;
- an Iwasawa maximal compact \(K\), a closed matrix embedding and the archimedean
  calculus data;
- an inducing character \(\chi\).

For these data, the property asserts that there are:

- a finite set `roots` of roots of \(A\) in the unipotent radical (`r.unipotentRoots`),
  each with a nonzero root functional \(B(\cdot,\beta)\);
- for each \(\beta \in \texttt{roots}\), a set \(Z_\beta \subseteq \mathbb C\) whose
  closure has empty interior,

such that `CoverTorusIntertwiningContinuationOn` holds for the compact-finite sections
\(\mathcal S\) and the domain `rootHyperplaneFamilyComplement r hA hT roots Z`.

Unwinding the definitions, this says the following. For every Weyl conjugation \(w\) and
every conjugate character, the intertwining operators \(M(w,\lambda)\varphi\) of all
compact-finite sections \(\varphi\), of every finite level, have continuations that are
holomorphic off the root hyperplanes \(B(\lambda,\beta)=c\) with
\(c \in \overline{Z_\beta}\), \(\beta \in \texttt{roots}\). Their values there are smooth
sections for the conjugate character. The roots and the sets \(Z_\beta\) do not depend
on the section, its level, the Weyl conjugation or the conjugate character. They may
depend on \(P\), \(\chi\), \(K\) and the other fixed data.

Take for \(Z_\beta\) the set of constants \(c\) of the singular hyperplanes
\(B(\lambda,\beta)=c\) of the operators of all compact-finite sections. Then the
condition is that, for each root, the closure of the set of singular constants has
empty interior. This is the criterion discussed on the page of
`CentralCoverTorusCommonDomainStatement`. The property explicitly requires each listed
root functional to be nonzero. The open density lemma
`rootHyperplaneFamilyComplement_isOpen_dense` uses this condition.

### Relation to the literature

Mœglin and Waldspurger fix a finite set \(\mathfrak F\) of \(K\)-types (IV.1.1, printed
p.135) and work with the sections whose \(K\)-types lie in \(\mathfrak F\). For these,
IV.1.11 (a) (printed p.141) gives a locally finite set of root hyperplanes that carries
the singularities of the Eisenstein series and of all the intertwining operators
\(M(w,\cdot)\). That set may depend on \(\mathfrak F\). The property here chooses the
roots and the sets \(Z_\beta\) before the section and its level, so one family of root
hyperplanes serves all compact-finite sections, that is, all finite sets of \(K\)-types
at once. Such a family need not be locally finite, which is why its constants are only
required to have closures with empty interior. IV.1.11 (a) does not give this
strengthening.

Kazhdan and Patterson treat their metaplectic coverings of \(\mathrm{GL}_r\) and sections
of varying finite level. For a root \(\alpha\) they set \(\omega_\alpha^n = \omega \circ
H_\alpha^n\) (p.110). They write \(\Omega_+\) for the closed positive chamber,
\(\langle \sigma(\omega), \alpha\rangle \ge 0\) for the positive roots \(\alpha\), and
\(\Omega_+^0\) for the open one, and \(T_\alpha = \{\omega : \omega_\alpha^n =
\|\cdot\|_{\mathbb A}\}\) (p.111).

- On p.110 the global intertwining operator \(I_w^*\) of the constant term is written as
  \(\prod_{\alpha>0,\ w\alpha<0} L(\omega_\alpha^n)\,L(\|\cdot\|_{\mathbb A}\,
  \omega_\alpha^n)^{-1}\) times the tensor product over the places \(v\) of the local
  operators \(I_{w,v}\) multiplied by \(L_v(\|\cdot\|_{\mathbb A}\,\omega_\alpha^n)\,
  L_v(\omega_\alpha^n)^{-1}\). The global Euler ratio restores the factors used in the
  local normalizations, which make the local factor the canonical \(K\)-invariant vector
  at almost all places. They note that the only singularities of \(I_w^*\) in the open
  chamber \(\Omega_+^0\) lie on the \(T_\alpha\).
- Theorem II.1.3 (p.111) takes an open set \(U \supseteq \Omega_+\) and a section \(f_0\)
  depending holomorphically on \(\omega \in U\). Its conclusion is that
  \[
    \omega \mapsto \prod_{\alpha > 0} L(\|\cdot\|_{\mathbb A}\,\omega_\alpha^n)\,
    E(g,\omega,f_0)
  \]
  is analytic on \(\Omega_+ \setminus \bigcup_{\alpha>0} T_\alpha\). The hyperplanes
  \(T_\alpha\) depend neither on the section nor on its level.

This is partial evidence for the property in that case. The Library's
`intertwiningOperator` applies the intertwining integral to the twisted section
\(\varphi_\lambda\) = `parameterTwist hK π φ λ` and multiplies the result by
\(m_Q(\pi(x))^{-w\lambda}\), which for fixed \(x \in E\) is an entire, nowhere vanishing
function of \(\lambda\). Deriving the property from their results still requires:

- a comparison of their operator with the Library's operator, through an identification
  of their quasi-characters \(\omega\) with the pairs \((\chi,\lambda)\), of their
  inducing model with the Library's sections, and of the Haar measures;
- control of the poles outside the positive chamber, for example through the functional
  equations of Theorem II.1.3, since the property asks for one open dense domain in the
  whole parameter space.

This module proves the property for no covering.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
  Cambridge University Press, 1995. The parts used are:
  - I.1.1, printed p.2, and I.1.3, printed pp.3–4: finite central coverings and their
    lifts; I.1.4 (i) and (ii), printed p.4: the conditions on the maximal compact
    subgroup; I.1.13, printed p.18: Haar measures and the integration formula in the
    Iwasawa decomposition (source `moeglin-waldspurger-1995-hypotheses-notation`);
  - I.2.17, printed pp.37–38: automorphic forms on \(U(\mathbb A)M(F)\backslash G\) and
    their slices normalized by \(m^{-\rho_P}\); I.2.18, printed pp.39–40: cuspidal forms
    and the cuspidal projection (source
    `moeglin-waldspurger-1995-automorphic-forms-growth`);
  - I.3.3 (1), printed pp.43–44: the decomposition of cuspidal forms by central
    characters; I.3.4, printed p.45: cuspidal components and the Proposition on the
    vanishing of a function whose cuspidal components vanish (source
    `moeglin-waldspurger-1995-cuspidal-components`);
  - II.1.1, printed pp.78–80: isotypic spaces, their twists \(\lambda\phi\) (II.1.1 (2),
    printed p.79), cuspidal data and their central characters; II.1.5, Proposition,
    printed pp.85–86: the definition of Eisenstein series and their domain of
    convergence; II.1.6, Proposition (i) and the proof of (ii), printed pp.87–88: the
    isotype of the intertwining integrals; II.1.7, printed pp.91–93: the sets \(W(M)\)
    and \(W(M,M')\) (pp.91–92), the Proposition (i) and (ii) on constant terms of
    Eisenstein series (p.92), and (5) and the unfolded summation (p.93) (source `moeglin-waldspurger-1995-eisenstein-definitions`);
  - IV.1.1–IV.1.6, printed pp.135–138: the fixed cuspidal datum and finite set of
    \(K\)-types, Eisenstein series as operator families, holomorphic and meromorphic
    families of operators and of sections (IV.1.3), the untwisted intertwining operators
    with values in a fixed finite-dimensional space (IV.1.4, printed p.137),
    singularities carried by root hyperplanes; IV.1.8, Theorem, and
    IV.1.9, Proposition (b), (c), (d), printed p.140: continuation of Eisenstein series
    and intertwining operators, and properties of the continuation; IV.1.11 (a), printed
    p.141: the locally finite set of root hyperplanes carrying the singularities (source
    `moeglin-waldspurger-1995-continuation-results`).
- J. Tits, *Reductive groups over local fields*, in Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33, part 1, American Mathematical Society, 1979,
  pp.29–69: 3.8.1 and 3.8.2, printed p.55, hyperspecial subgroups as the integral points
  of smooth group schemes with reductive reduction, and their maximality among compact
  subgroups (source `tits-1979-reductive-groups-local-fields`).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), pp.187–234: Theorem 2.3, p.191, and the corollary of
  §8.6, p.226, for the per-section continuation
  `CoverEisensteinMeromorphicContinuationStatement` (source
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`).
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
  §II.1, pp.107–111: the expression for \(I_w^*\) on p.110, and Theorem II.1.3 and the
  paragraph before it on p.111 (source
  `kazhdan-patterson-1984-metaplectic-forms`).
