# Arthur's constants c^G_M(Y)

## Sources

- J. Arthur, *The local behaviour of weighted orbital integrals*, Duke
  Math. J. 56 (1988), §12, printed pp. 283–284 (PDF pp. 61–62), identifier
  `arthur-1988-local-behaviour-weighted-orbital-integrals`, SHA-256
  `f8e6bb69531616bbb36b6170397a638ca5b9d0ee7eae42dc6bcc15412765e589`: with
  $d=\dim(A_M/A_G)$, $\xi_{P,m}(X)$ the homogeneous component of degree
  $m$ of $\xi_P(X)\in S(\mathfrak a_M)$, the number
  \[
   c_i=\sum_{P\in\mathcal P(M)}(\xi_{P,d}(X_i),\nu)\,\theta_P(\nu)^{-1}
   \qquad(12.5)
  \]
  enters Lemma 12.1; the expression is independent of the point $\nu$.
- Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
  vol. 2, IX.1.6, printed pp. 992–993 (PDF pp. 432–433), identifier
  `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`: for
  $Y\in U(G)$, with $d$ the difference of the dimensions of
  $\mathcal A_{\widetilde M}$ and $\mathcal A_{\widetilde G}$ and
  $\mu_{\widetilde P,d}(Y)$ the homogeneous component of degree $d$ of
  $\mu_{\widetilde P}(Y)$, viewed as a polynomial on
  $\mathcal A^*_{\widetilde M,\mathbb C}$,
  \[
   c^{\widetilde G}_{\widetilde M}(Y)=\sum_{\widetilde P\in\mathcal
   P(\widetilde M)}\langle\mu_{\widetilde P,d}(Y),\nu\rangle\,
   \epsilon^{\widetilde G}_{\widetilde P}(\nu),
  \]
  for $\nu\in\mathcal A^*_{\widetilde M,\mathbb C}$ sufficiently regular,
  where $\epsilon^{\widetilde G}_{\widetilde P}=(\theta^{\widetilde
  G}_{\widetilde P})^{-1}$ in Arthur's notation; "L'expression ci-dessus ne
  dépend pas de $\nu$."

The projection $\mu_P$ is `arthurProjection` of the module
`Langlands/Stabilization/Local/Archimedean/ArthurProjection.lean`; the
chambers, simple roots, Gram volumes and $\theta_P$ follow the conventions of
`Langlands/LinearAlgebra/GMFamilies.lean`.

## Definitions

`RealLeviDatum L H E` packages the Lie algebra data of a Levi subgroup
$\widetilde M$ of a real twisted group, relative to a split Cartan
subalgebra $\mathfrak h$ (`H`, `Langlands.Algebra.HarishChandra.IsSplitCartan`)
of the complex Lie algebra $\mathfrak g$ (`L`):

- `R` is a root set (`isRootSet`, `Langlands.GMFamily.IsRootSet`) in a real
  inner product space $E$, and `a` is a Levi space of `R` (`isLeviSpace`,
  `Langlands.GMFamily.IsLeviSpace`). In the application $E=\mathfrak
  a_{\widetilde M_0}$ for a minimal Levi subgroup $\widetilde
  M_0\subseteq\widetilde M$, `R` is its restricted root system (possibly
  nonreduced) and `a` is $\mathfrak a_{\widetilde M}$.
- `ι : a →ₗ[ℝ] H` embeds $\mathfrak a_{\widetilde M}$ as a totally real
  subspace of $\mathfrak h$ (`totallyReal`: $\iota x+i\,\iota y=0$ forces
  $x=y=0$). The ambient space $E$ itself need not lie in $\mathfrak h$:
  the torus of $\mathfrak h$ is any maximal torus of $\widetilde M$.
- `root_restrict`: on $\mathfrak a$ every weight of $\mathfrak h$ with a
  nonzero weight space equals $x\mapsto\langle r,x\rangle$ for some
  $r\in R$ or $r=0$. `root_lift`: every $r\in R$ that is nonzero on
  $\mathfrak a$ agrees on $\mathfrak a$ with such a weight. Together they
  say that the roots of $\mathfrak h$ and the elements of `R` have the same
  nonzero restrictions to $\mathfrak a$, the roots of $A_{\widetilde M}$.
  So the chambers of `Langlands.GMFamily.parabolics R a` are the chambers
  of $\mathcal P(\widetilde M)$.
- `A` is the Lie subalgebra $\mathfrak a_{\widetilde M}\otimes\mathbb C$, the
  complex span of $\iota(\mathfrak a)$ (`span_eq`);
  `RealLeviDatum.ι_mem_A` records $\iota(\mathfrak a)\subseteq A$.
- `B` is a bilinear form on $\mathfrak g$, invariant
  ($B([x,y],z)=B(x,[y,z])$) and equal to the inner product on $\mathfrak a$
  (`B_real`).
- `m₁` is $\mathfrak m_1$: the elements of the centralizer $\mathfrak m$ of
  $A$ that are $B$-orthogonal to $\iota(\mathfrak a)$.
- For a chamber $S\in$ `Langlands.GMFamily.parabolics R a` (the roots
  positive at a regular point of $\mathfrak a$, standing for
  $P\in\mathcal P(\widetilde M)$), `P₁ S` is
  $\mathfrak p_1=\mathfrak m_1\oplus\mathfrak u_P$ with $\mathfrak u_P$ the
  sum of the root spaces of the weights that agree on $\mathfrak a$ with an
  element of $S$, and `V S` is the opposite nilradical $\mathfrak u_{\bar
  P}$, the sum of the root spaces of the weights that agree on $\mathfrak a$
  with the negative of an element of $S$. These equations are required
  only for chambers; for other sets the sum need not be a subalgebra.

From a datum `D`:

- `RealLeviDatum.codim D` is $d=\dim\mathfrak a_{\widetilde M}-
  \dim\mathfrak a_{\widetilde G}$, with $\mathfrak a_{\widetilde G}$ the
  common kernel `Langlands.GMFamily.centralSpace R` of the roots.
- `RealLeviDatum.theta D S ν` is
  $\theta_P(\nu)=\mathrm{vol}(\mathfrak a^G_M/\mathbb Z(\Delta_P^\vee))^{-1}
  \prod_{\alpha\in\Delta_P}\nu(\alpha^\vee)$ at a complex linear form
  $\nu$ on $A$, that is, a point of $\mathcal A^*_{\widetilde M,\mathbb C}$,
  computed with the vectors `Langlands.GMFamily.simpleRoots a S` in place of
  the coroots and their Gram volume. These vectors are positive multiples of
  the coroots, and rescaling each vector by a positive number changes the
  Gram volume and the product by the same factor
  (`Langlands.GMFamily.thetaOf_smul`), so the value is Arthur's.
- `homogeneousEvaluation d ν s` is $\langle s_d,\nu\rangle$, the value at
  $\nu$ of the homogeneous component of degree $d$ of
  $s\in\mathrm{Sym}(A)$: the coefficient of $t^d$ in $s(t\nu)$.
- `RealLeviDatum.arthurConstant D ν Y` is
  $\sum_{P\in\mathcal P(\widetilde M)}\langle\mu_{P,d}(Y),\nu\rangle\,
  \theta_P(\nu)^{-1}$, the constant $c^{\widetilde G}_{\widetilde M}(Y)$
  computed at $\nu$.

## The statement

`ArthurConstantIndependenceStatement`: for every finite-dimensional complex
Lie algebra $\mathfrak g$ with a split Cartan subalgebra $\mathfrak h$,
every datum `D` and every $Y\in U(\mathfrak g)$, the value of
`D.arthurConstant ν Y` is the same at all points $\nu$ at which every
$\theta_P(\nu)$, $P\in\mathcal P(\widetilde M)$, is nonzero. This is the
independence asserted by both sources, so that
$c^{\widetilde G}_{\widetilde M}(Y)$ is well defined as the common value.
It is stated for every $Y$, as in Mœglin–Waldspurger; Arthur uses it for
elements invariant under the torus.

## Why it holds

Let $P,P'\in\mathcal P(\widetilde M)$ be adjacent, with common wall the
kernel $\mathfrak a_{L}$ of a simple root $\alpha$ in $\mathfrak a$, and let
$Q\supseteq P,P'$ be the parabolic subalgebra with Levi component
$\mathfrak l$, the centralizer of $\mathfrak a_L$. Because $B$ is invariant,
root spaces are $B$-orthogonal to $\mathfrak h$, and one checks
$\mathfrak p_1(P)\subseteq\mathfrak p_1(Q)$; the decomposition of
`ArthurDecompositionStatement` for $P$, regrouped along
$\mathfrak a=\mathfrak a_L\oplus\mathbb R\alpha^\vee$ and
$\mathfrak u_{\bar P}=\mathfrak u^{\mathfrak l}_{\bar P}\oplus
\mathfrak u_{\bar Q}$, is a decomposition for $Q$. Hence $\mu_Q(Y)$ is the
image of $\mu_P(Y)$ under the projection
$\mathrm{Sym}(\mathfrak a)\to\mathrm{Sym}(\mathfrak a_L)$ along
$\alpha^\vee$, and likewise for $P'$. So $\langle\mu_{P,d}(Y),\nu\rangle=
\langle\mu_{P',d}(Y),\nu\rangle$ whenever $\nu(\alpha^\vee)=0$: the
polynomials $\nu\mapsto\langle\mu_{P,d}(Y),\nu\rangle$ form a
$(\widetilde G,\widetilde M)$-family (`Langlands.GMFamily.IsFamily` on the
real points $\nu=i\Lambda$). By Arthur's lemma on such families
(`Langlands.GMFamily.SmoothExtensionStatement`) the sum is regular across
the walls; it is a rational function of $\nu$, homogeneous of degree
$d-d=0$, hence constant. This file states the result and does not prove it.

## Choices

- Mœglin–Waldspurger define $M_1$ as the neutral component of the common
  kernel of the characters of $M$ in $X^*(M)^{\Gamma_{\mathbb R},\theta}$.
  Its Lie algebra is the derived algebra of $\mathfrak m$ plus the
  complement of $\mathfrak a_{\widetilde M}$ in the centre on which those
  characters vanish. It equals the $B$-orthogonal of $\mathfrak
  a_{\widetilde M}$ in $\mathfrak m$, as defined here, when that complement
  is $B$-orthogonal to $\mathfrak a_{\widetilde M}$, for example for a form
  invariant under $\theta$ and a Cartan involution. The derived algebra is
  always $B$-orthogonal to the centre by invariance. The choice matters:
  another complement of $\mathfrak a_{\widetilde M}$ in $\mathfrak m$ changes
  $\mu_P$ and can destroy the family property above.
- The decomposition $\mathfrak g=\mathfrak p_1\oplus A\oplus
  \mathfrak u_{\bar P}$ and $\mathfrak m=\mathfrak m_1\oplus A$ are not
  fields of the datum: they follow from the split Cartan subalgebra and from
  the nondegeneracy of $B$ on $A$, which `B_real` and `totallyReal` give.
- The points $\nu$ are complex linear forms on $A$, as in
  Mœglin–Waldspurger; Arthur takes $\nu\in i\mathfrak a_M^*$.
