# Fixed cosets over strictly Henselian discrete valuation rings

This module states, and does not prove, five propositions in the namespace
`Langlands.Endoscopy.Weighted`. The first is the fixed-coset assertion
`HenselianFixedCosetStatement` over a strictly Henselian discrete valuation
ring. Three are ingredients of its proof
(`HenselianFixedCosetRegularCocharacterStatement`,
`HenselianFixedCosetTorusStatement`, `HenselianFixedCosetUnipotentStatement`).
The last, `HenselianFixedCosetReductionStatement`, says that these three
together with `Dynamic.IntegralLimitStatement` (module
`Langlands.GroupScheme.Dynamic.IntegralLimitStatement`) imply the first.

## Setting

All five share the following hypotheses. Each statement lists in its Lean
binders exactly the ones it uses.

- $R$ is a domain that is a valuation ring, a Henselian local ring with
  separably closed residue field, and Noetherian; so $R$ is a strictly
  Henselian discrete valuation ring or a separably closed field. $K$ is its
  fraction field, of characteristic zero.
- $G$ is a connected reductive group over $K$ (`IsConnectedReductive G`) and
  $M$ an integral model of $G$ over $R$ (`IntegralModel R K G`) that is
  reductive (`IsReductive M.group`); $M(R) \subseteq G(K)$ is
  `M.integralPoints`.
- $\alpha$ is an automorphism of $G$ with $\alpha^m = 1$ for some $m > 0$
  invertible in $R$, and $\alpha$ extends to an automorphism of $M$ (some
  `f : M.Hom M α.asIso.hom` with `IsIso f.hom`).
- $i : D \to G$ is a neutral representative of the fixed subgroup of
  $\alpha$ (`IsConnectedFixed α i`, module `PrimeToFixed`), and $j = i(K)$ is
  the induced map on rational points.
- Where it appears, $N$ is a reductive model of $D$ over $R$ and
  `e : N.Hom M i` a model homomorphism over $i$ that is a closed subgroup.
- Where it appears, $\chi$ is a cocharacter of `M.group` and
  $\lambda : \mathbb G_{m,K} \to G$ its generic fibre,
  `Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom = lam`,
  with $\alpha \circ \lambda = \lambda$ (`lam ≫ α.asIso.hom = lam`). The
  subgroup functors $P_G(\lambda)$, $Z_G(\lambda)$ and $U_G(\lambda)$ are
  `Dynamic.parabolic`, `Dynamic.centralizer` and `Dynamic.unipotent`.

## Statements

**`HenselianFixedCosetStatement`.** In the setting with $N$ and $e$, every
$x \in G(K)$ with $x^{-1}\alpha(x) \in M(R)$ can be written $x = j(d)\,k$ with
$d \in D(K)$ and $k \in M(R)$.

**`HenselianFixedCosetRegularCocharacterStatement`.** In the setting with $N$
and $e$ (the integrality of $\alpha$ and the invertibility of $m$ are not
assumed), there are a cocharacter $\chi_N$ of `N.group` over $R$, a
commutative group scheme $T_R$ over $R$ that is a split torus
(`IsSplitTorus T.toGrp`, an isomorphism with $\mathbb G_m^I$ for a finite
index set $I$) and a homomorphism $t : T_R \to M$ that is a closed subgroup
(`IsClosedSubgroup t`, a closed immersion) with the following property. Let
$\lambda$ be the generic fibre of $e \circ \chi_N$, read in $G$ through
`M.genericIso`. Then the centralizer $Z_G(\lambda)$ is represented
(`Dynamic.centralizer lam`, `IsRepresentedBy`) by the generic fibre of $t$,
`(GroupScheme.baseChange (Spec.algebraMap R K)).map t ≫ M.genericIso.hom`,
read in $G$ the same way.

**`HenselianFixedCosetTorusStatement`.** Let $\chi$ be a cocharacter of $M$
whose generic fibre $\lambda$ is $\alpha$-fixed. Suppose that $Z_G(\lambda)$
is represented by the generic fibre, read in $G$, of a closed subgroup
$t : T_R \to M$ with $T_R$ a split torus over $R$; this is the form of the
conclusion of the previous statement. Then every $z \in Z_G(\lambda)(K)$ with
$z^{-1}\alpha(z) \in M(R)$ is $j(d)\, z_0$ with $d \in D(K)$,
$j(d) \in Z_G(\lambda)(K)$ and $z_0 \in M(R)$. (The finiteness of the order of
$\alpha$ is not assumed here.)

**`HenselianFixedCosetUnipotentStatement`.** If $\chi$ is a cocharacter of
$M$ with $\alpha$-fixed generic fibre $\lambda$, then every
$u \in U_G(\lambda)(K)$ with $u^{-1}\alpha(u) \in M(R)$ is $j(d)\, k$ with
$d \in D(K)$ and $k \in M(R)$.

**`HenselianFixedCosetReductionStatement`.**
`Dynamic.IntegralLimitStatement → HenselianFixedCosetRegularCocharacterStatement →
HenselianFixedCosetTorusStatement → HenselianFixedCosetUnipotentStatement →
HenselianFixedCosetStatement`, all in the same universe.

## Mathematical origin

`HenselianFixedCosetStatement` is the first step of the proof of Lemma 5.7(i)
of J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue, intégrales
orbitales* (manuscript dated 15 May 2006, source
`waldspurger-endoscopie-tordue-2006-manuscript`, pp. 65–66), stated over a
general strictly Henselian discrete valuation ring. In the manuscript, $\alpha$
is conjugation by an element $\eta$ of finite order prime to $p$ in the
twisted hyperspecial set $\tilde K(\mathfrak o)$, so that
$x^{-1}\eta x \in \tilde K(\mathfrak o)$ is
$x^{-1}\alpha(x) \in K(\mathfrak o)$. For such $x \in G(F)$, step (1) of the
proof of (i) shows $x \in G_\eta K(\mathfrak o^{nr})$, and the following
paragraph strengthens this to $x \in G_\eta(F^{nr}) K(\mathfrak o^{nr})$.
Take $R = \mathfrak o^{nr}$, the ring of integers of the maximal unramified
extension $F^{nr}$ (or of its completion). The present statement then gives
this conclusion for every $x \in G(F^{nr})$ with
$x^{-1}\alpha(x) \in K(\mathfrak o^{nr})$, in particular for those $x$. The
characteristic-zero local-field form of the lemma is
`IntegralFixedCosetStatement` (module `IntegralFixedCoset`). The statement
here does not assume `WaldspurgerGroupBound` or the equality
$N(R) = j^{-1}(M(R))$.

The decomposition into three ingredients is derived here. It follows a route
through the Iwasawa factorization rather than Waldspurger's normal form
$\mathrm{Int}(k)(\eta) = \nu\theta^*$.

- *Regular cocharacter.* Over the strictly Henselian ring $R$ the reductive
  group $N$ has a split maximal torus $S$
  (`Langlands.GroupScheme.strictHenselianSplitMaximalTorus`), whose generic
  fibre is a maximal torus of $D$. Over an algebraic closure of $K$, the
  automorphism $\alpha$ has finite order in characteristic zero, so it is
  semisimple in the sense of R. Steinberg, *Endomorphisms of linear algebraic
  groups*, Mem. Amer. Math. Soc. 80 (1968), source
  `steinberg-1968-endomorphisms-linear-algebraic-groups`, p. 51. By
  Theorem 7.5 there (printed p. 51), $\alpha$ fixes a Borel subgroup $B$ and a
  maximal torus $T_0 \subseteq B$. The sum of the positive coroots for $B$ is
  an $\alpha$-fixed cocharacter of $T_0$ on which no root vanishes, so the
  centralizer in $G$ of the torus $(T_0^\alpha)^\circ$ is $T_0$. Hence
  $(T_0^\alpha)^\circ$ is a maximal torus of the neutral fixed group. All
  maximal tori of that group are conjugate in it, so the centralizer in $G$
  of each of them, in particular of the generic fibre of $S$, is a maximal
  torus $T$ of $G$. Read in $M$ through $e$, the torus $S$ is a closed split
  torus of $M$. Its centralizer $Z_M(S)$ is a closed subgroup of $M$ that is
  reductive over $R$ (B. Conrad, *Reductive group schemes*, source
  `conrad-2014-reductive-group-schemes`, printed p. 83, the paragraph before
  Remark 3.1.5; in the Library `Langlands.GroupScheme.RelativeTorusCentralizerReductiveStatement`,
  proved as `relativeTorusCentralizerReductive`). Centralizers are defined
  functorially, so the generic fibre of $Z_M(S)$ is the centralizer in $G$
  of the generic fibre of $S$, which is $T$. Over the strictly Henselian ring
  $R$, $Z_M(S)$ has a split maximal torus $T_R$
  (`Langlands.GroupScheme.strictHenselianSplitMaximalTorus` again). Its
  generic fibre is a maximal torus of the torus $T$, hence $T$ itself, so
  $T_R$ is a closed split torus of $M$ with generic fibre $T$. A cocharacter
  $\chi_N$ of $S$ outside the finitely many kernels of the nonzero weights of
  $S$ on $\operatorname{Lie}(G)$ has centralizer $Z_G(\lambda) = T$. The
  statement records the closed split torus $T_R$ of $M$, not only the
  maximal torus $T$ of $G$, because the torus case argues with the integral
  points of $T_R$.
- *Torus case.* The generic fibre of $t$ identifies $Z_G(\lambda)(K)$ with
  $T_R(K) \cong (K^\times)^I$. Since $t$ is a closed immersion of affine
  $R$-schemes, a point of $T_R(K)$ whose image lies in $M(R)$ lies in
  $T_R(R) \cong (R^\times)^I$; so the integral points of $Z_G(\lambda)(K)$
  are the points of $T_R(R)$. If $R$ is a field there is nothing to prove.
  Otherwise the valuation identifies $Z_G(\lambda)(K)$ modulo its integral
  points with the cocharacter lattice $\mathbb Z^I$, compatibly with
  $\alpha$, which preserves $Z_G(\lambda)$ because it fixes $\lambda$.
  If $z^{-1}\alpha(z)$ is integral, the class $\mu$ of $z$ is
  $\alpha$-fixed, so $\mu$ factors through the neutral fixed group $D$. For a
  uniformizer $\varpi$, the point $d = \mu(\varpi)$ lies in $D(K)$ and in
  $Z_G(\lambda)(K)$, and $j(d)^{-1} z$ is integral.
- *Unipotent case.* $U_M(\chi)$ is a smooth closed subgroup of $M$ with
  generic fibre $U_G(\lambda)$ (Conrad, Theorem 4.1.7, printed pp. 112–113).
  Over the strictly
  Henselian $R$, $\chi$ factors through a split maximal torus of $M$. So
  $U_M(\chi)$ has a filtration by normal subgroups, defined by the weights of
  $\chi$, whose successive quotients are vector groups (Conrad,
  Proposition 5.1.16(2), printed p. 147). The filtration is $\alpha$-stable
  because $\alpha$ fixes $\lambda$. On a quotient $V$, a vector
  $v \in V(K)$ with $\alpha(v) - v \in V(R)$ is the sum of the
  $\alpha$-fixed vector $m^{-1}\sum_{0 \le i < m} \alpha^i(v)$ and an element
  of $V(R)$. This averaging uses that $m$ is invertible in $R$. In
  characteristic zero the $\alpha$-fixed points of a unipotent group form a
  connected group, which lies in $D$. An induction along the filtration
  then writes $u$ as $j(d)\,k$.

The reduction combines them with the integral Iwasawa factorization
`HenselianParabolicCovering.exists_integral_mul_parabolic` (module
`Langlands.GroupScheme.HenselianIwasawaFactorization`). Let $\lambda$ be the
cocharacter given by the regular-cocharacter statement. It is
$\alpha$-fixed because it factors through $D$. Write $x = q\,k$ with
$q \in P_G(\lambda)(K)$ and $k \in M(R)$. Then $q^{-1}\alpha(q)$ is integral.
Let $z = \lim_{t \to 0} \lambda(t)\, q\, \lambda(t)^{-1}$, the
$Z_G(\lambda)$-component of $q$ (Conrad–Gabber–Prasad, Proposition 2.1.8(2),
printed p. 53). By `Dynamic.IntegralLimitStatement` the limit
$z^{-1}\alpha(z)$ of $q^{-1}\alpha(q)$ is integral. The torus case writes
$z = j(d)\,z_0$ with $z_0$ integral. The unipotent case applies to the
remaining factor $z_0 (z^{-1} q) z_0^{-1} \in U_G(\lambda)(K)$.
