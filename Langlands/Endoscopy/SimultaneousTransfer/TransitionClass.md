# Pairing stable transversals under a change of auxiliary data

This module proves `TransitionClassStatement`, stated in
[`Transition.lean`](Transition.md), as the theorem
`Langlands.Endoscopy.SimultaneousTransfer.transitionClass`. The statement is
the class comparison of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.11(i)
(`moeglin-waldspurger-2016-twisted-stabilization-1`). The Lean proof below
works with group schemes over an algebraic closure and Galois descent. It
does not follow the source's argument step by step. Only the standard axioms
are used.

## The statement

Let $F$ be a field of characteristic zero with algebraic closure $\bar F$.
There are two [auxiliary extensions](Auxiliary.md):
$E$ with projection $\pi_E : J\to H$ intertwining $\varphi$ and $\theta$, and
$B$ with projection $\pi_B : V\to K$ intertwining $\psi$ and $\sigma$. A
`ChartIso` $I$ consists of a group isomorphism $i : H\cong K$ and an offset
$a\in K(F)$ with $i\theta=\operatorname{Int}(a)\,\sigma\, i$. Its map of
points is $I(x)=i(x)a$. Twisted conjugation is
$\operatorname{conj}_x(p)=x^{-1}p\,\varphi(x)$, and
$\operatorname{conj}_{xy}=\operatorname{conj}_y\circ\operatorname{conj}_x$.

Take regular points $p\in J(F)$ and $q\in V(F)$ (`Regular`) with
$I(\pi_E p)=\pi_B q$, and suppose that the fixed group of the twisted
adjoint action at $\pi_E p$ has a regular model (`RegularModel`). In
particular that model is commutative. Then every transversal $R$
(`StableRepresentatives`) of the rational classes in the geometric class of
$p$ is in bijection with a transversal $U$ for $q$. Corresponding elements
$r\leftrightarrow z$ satisfy $I(\pi_E r)=\pi_B z$, and they are simultaneous
geometric conjugates of $(p,q)$ (`ChartIso.joint`).

Below, $\operatorname{ext}$ is the extension of rational points to
$\bar F$-points and $\bar\pi$ is the base change of a projection to $\bar F$.
By `StableRepresentatives.geometricConjugate_iff`, $r$ is geometrically
conjugate to $p$ exactly when
$\operatorname{ext} r=\operatorname{conj}_x(\operatorname{ext} p)$ for some
$x\in J(\bar F)$.

## Auxiliary lemmas

- `map_conj_of_comm`: a homomorphism intertwining two automorphisms
  intertwines the twisted conjugations. `map_hom_map_inv`, `map_inv_map_hom`
  and `fixed_comap_inv` are bookkeeping lemmas for isomorphisms.
  `grp_hom_cancel_epi` cancels an epimorphic homomorphism of group schemes.
- `ChartIso.map_conj`: since $i(\theta(g))=a\,\sigma(i(g))\,a^{-1}$, we get
  $I(\operatorname{conj}^\theta_g x)=\operatorname{conj}^\sigma_{i(g)}(I(x))$.
  `ChartIso.map_injective` holds because $i$ is an isomorphism.
  `ChartIso.adjointAt_comp` says that $i$ carries the twisted adjoint action
  at $P$ to the one at $I(P)$. `ChartIso.represents` follows from it: a model
  $Z\to H$ of the fixed group at $P$ composed with $i$ is a model of the fixed
  group at $I(P)$.
- `ChartIso.baseChange` is the chart over $\bar F$, with offset
  $\operatorname{ext} a$. `ChartIso.baseChange_map_ext` says that it commutes
  with $\operatorname{ext}$.
- `map_gal`: base-changed homomorphisms commute with Galois conjugation of
  points. `gal_fix_of`: suppose
  $\operatorname{conj}_{x\,\tau(x)^{-1}}$ fixes $\operatorname{ext} p$. Then
  $\operatorname{conj}_x(\operatorname{ext}p)$ is fixed by $\tau$.
  `geometricConjugate_conj`: geometric conjugacy is preserved by rational
  twisted conjugation.
- `Auxiliary.projBar_conj`: $\bar\pi$ intertwines the twisted conjugations
  over $\bar F$. `Auxiliary.projectBar_surjective`: $\bar\pi$ is surjective on
  $\bar F$-points, by `inducedTorusQuotientPointSurjectivity` over $\bar F$.

## Key lemma

`Auxiliary.fixes_of_project_fixes`. Let $q\in J(F)$ be twisted semisimple.
Suppose the fixed group of the twisted adjoint action
$\operatorname{Ad}_\theta(\pi q)$ at $\pi q$ has a commutative model
$i_Z : Z\to H$. Let $w\in J(\bar F)$ be such that $\bar\pi w$ fixes
$\operatorname{ext}(\pi q)$ under twisted conjugation. Then $w$ fixes
$\operatorname{ext} q$.

Proof. By `StableRepresentatives.conj_eq_self_iff`, fixing the point is the
same as being a point of the fixed group of the twisted adjoint action. So
$\bar\pi w$ lies in the image of $Z_{\bar F}$
(`StableRepresentatives.mem_range_of_fixed`).

1. The automorphism $\varphi$ is geometrically inner (`innerUp`). So over
   $\bar F$ the twisted adjoint action $\operatorname{Ad}_\varphi(q)$ is
   inner, given by an element $s$. Twisted semisimplicity gives a Borel pair
   $(B_0,T)$ preserved by it. By `mem_torus_of_preserves_borelPair`, $s$ lies
   in the maximal torus $T$, so the action fixes $T$ pointwise.
2. Let $D$ be the image of $T\to J_{\bar F}\to H_{\bar F}$
   (`HomImage.exists_image`), with $r : T\to D$. The kernel of $\pi$ is the
   central image of $C$. So $\bar\pi$ is a central fppf surjection, and $D$ is
   a maximal torus of $H_{\bar F}$
   (`IsMaximalTorus.image_of_centralFppfHom`). Since $D$ is smooth, hence
   reduced, $r$ is an epimorphism
   (`SurjectiveReducedEpi.over_epi_of_surjective`).
3. The projection intertwines $\operatorname{Ad}_\varphi(q)$ with
   $\operatorname{Ad}_\theta(\pi q)$ (`adjointAt_hom_comp_π`). Cancelling $r$
   shows that $D$ is fixed by $\operatorname{Ad}_\theta(\pi q)$. Base change
   of the model (`endomorphismFixedSubgroup_baseChange`) then puts $D$ inside
   the image of $Z_{\bar F}$. Since $Z$ is commutative, $\bar\pi w$
   centralizes $D$. By `maximalTorusCentralizer` (the centralizer of a
   maximal torus of a connected reductive group is the torus),
   $\bar\pi w\in D(\bar F)$.
4. Lift $\bar\pi w$ to the torus `T` with `exists_epi_lift_of_surjective`:
   after an epimorphic base change $q'$ there is a point $w'$ of $T$ with
   $r(w')=\bar\pi w$. Then $w q'$ and $j(w')$ have the same image under
   $\bar\pi$. By the fppf quotient description of $\bar\pi$, they differ by a
   point $c$ of the central subgroup:
   $j(w') = (w q')\cdot i(c)$. Both $j(w')$ (by step 1) and $i(c)$
   (`i_comp_adjointAt_hom`) are fixed by $\operatorname{Ad}_\varphi(q)$. So
   $w q'$ is fixed, and cancelling the epimorphism $q'$ shows that $w$ is
   fixed.

## Main argument

In each statement below, "the key lemma at $p$" means its conclusion for
every $w\in J(\bar F)$.

- `eq_of_project_eq`. Assume the key lemma at $p$. Let $a$ and $b$ be
  geometric conjugates of $p$ with $\pi a=\pi b$. Then $a=b$. Proof: write
  $\operatorname{ext} a=\operatorname{conj}_{x_a}(\operatorname{ext} p)$ and
  $\operatorname{ext} b=\operatorname{conj}_{x_b}(\operatorname{ext} p)$.
  The projections show that $\bar\pi(x_a x_b^{-1})$ fixes
  $\operatorname{ext}(\pi p)$. By the key lemma, $x_a x_b^{-1}$ fixes
  $\operatorname{ext} p$, so $\operatorname{ext}a=\operatorname{ext}b$.
  Conclude because $\operatorname{ext}$ is injective.
- `lift_conj`. Suppose $\operatorname{conj}_h(\pi a)=\pi b$ with
  $h\in H(F)$. Lift $h$ to $x\in J(F)$ (`Auxiliary.project_surjective`).
  `eq_of_project_eq` then gives $\operatorname{conj}_x a=b$.
- `chart_fix_iff`. Suppose $v\in J(\bar F)$ and $u\in V(\bar F)$ satisfy
  $i(\bar\pi_E v)=\bar\pi_B u$. Then $\bar\pi_E v$ fixes
  $\operatorname{ext}(\pi_E p)$ if and only if $\bar\pi_B u$ fixes
  $\operatorname{ext}(\pi_B q)$. This uses the base-changed chart, which is
  injective and intertwines the twisted conjugations.
- `exists_partner`. Assume the key lemma at $q$. Every geometric conjugate
  $r$ of $p$ has a partner $z$, a geometric conjugate of $q$, with
  $I(\pi_E r)=\pi_B z$ and `ChartIso.joint`. Proof: write
  $\operatorname{ext} r=\operatorname{conj}_x(\operatorname{ext}p)$ and
  choose $y\in V(\bar F)$ with $\bar\pi_B y=i(\bar\pi_E x)$. Fix $\tau$ in
  the Galois group. Since $r$ is rational, $x\,\tau(x)^{-1}$ fixes
  $\operatorname{ext}p$ (`StableRepresentatives.conj_mul_inv_gal`), so its
  projection fixes $\operatorname{ext}(\pi_E p)$. By `chart_fix_iff`,
  $\bar\pi_B(y\,\tau(y)^{-1})$ fixes $\operatorname{ext}(\pi_B q)$. By the key
  lemma at $q$, $y\,\tau(y)^{-1}$ fixes $\operatorname{ext} q$. Hence
  $\operatorname{conj}_y(\operatorname{ext} q)$ is Galois fixed
  (`gal_fix_of`). It descends to a rational point $z$
  (`TorusTransporter.exists_rationalExtend_of_fixed`; this is where the
  characteristic-zero hypothesis enters, making $\bar F/F$ Galois). The
  equality $I(\pi_E r)=\pi_B z$ is checked after $\operatorname{ext}$, and
  $(x,y)$ witnesses `ChartIso.joint`.
- `exists_preimage`. Assume the key lemma at $p$. This is the same argument
  in the other direction, with $i^{-1}$. Every geometric conjugate $z$ of $q$
  has a geometric conjugate $r$ of $p$ with $I(\pi_E r)=\pi_B z$.
- `exists_pairedTransversal`. The key lemma holds at $p$ with the given
  regular model at $\pi_E p$. It also holds at $q$, with the model
  transported by `ChartIso.represents` to $I(\pi_E p)=\pi_B q$. Twisted
  semisimplicity of $p$ and $q$ comes from their regular models. Choose a
  partner $f(r)$ for each $r\in R$. It is regular by
  `StableRepresentatives.regular_of_geometric` and
  `StableRepresentatives.full_torus`. Let $U$ be the image of $f$.
  - Injectivity of $f$: equal partners give equal projections, since $I$ is
    injective, and then `eq_of_project_eq` applies.
  - Uniqueness in $U$: suppose $\operatorname{conj}_g f(r)=f(r')$ with
    $g\in V(F)$. By `ChartIso.map_conj`,
    $\operatorname{conj}_{i^{-1}(\pi_B g)}(\pi_E r)=\pi_E r'$. `lift_conj` at
    $p$ and uniqueness in $R$ give $r=r'$.
  - Covering: let $z$ be a geometric conjugate of $q$. `exists_preimage`
    gives $r_0$. Covering for $R$ gives $r\in R$ and $g$ with
    $\operatorname{conj}_g r=r_0$. Then
    $\operatorname{conj}_{i(\pi_E g)}(\pi_B f(r))=\pi_B z$, and `lift_conj`
    at $q$ conjugates $f(r)$ to $z$ rationally.

  The bijection $R\simeq U$ is $r\mapsto f(r)$.
- `transitionClass` applies `exists_pairedTransversal`.
