# Proof that an inner identification is a geometric inner twist

`geometricTwist` proves `GeometricTwistStatement`
(`Langlands/Stabilization/Singular/GeometricTwist.lean`): for connected
reductive $J,G$ over a field $F$ and an inner identification $e$ from $J$ to
$G$, the isomorphism $e_{\bar F}$ recovered from the local isomorphism
`e.ψ` satisfies `IsInnerGeometric`, and test-wise compatibility
$i\,r=\operatorname{Int}(g)\,e\,j$ makes $e_{\bar F}j_{\bar F}$ and
$i_{\bar F}r_{\bar F}$ conjugate. The statement is the change of description
of centralizers in Kottwitz, *Stable trace formula: elliptic singular terms*
(1986), §9.6, p. 394; the argument below is the one implemented in Lean.

## Computations on an arbitrary cover

The first part of the module works for a local isomorphism
$\psi$ from $J$ to $G$ on an arbitrary cover $U\to S$. Points of the base
change of $G$ to $U$ over a test scheme $T\to U$ are identified with points
of $G$ over $T$ by `baseChangePointsEquiv`, and `toBaseChangeIso_hom_points`
says that on such points the recovered isomorphism is $\psi$ at the test point
$T\to U$. Write $P_0$ for $U$ seen over itself by the identity.

- `conj_toBaseChangeIso_points`: for an automorphism $a$ of $U$ over $S$,
  the Galois conjugate
  $D_G\circ (a^*\psi_U)\circ D_J^{-1}$ of the recovered isomorphism, built
  from the descent isomorphisms `descentBaseChangeIso`, acts on points over
  $T$ as $\psi$ at the test point moved by $a$. The proof combines
  `baseChangePointsEquiv_descent`, `baseChangePointsEquiv_comp`,
  `toBaseChangeIso_hom_points` and the naturality of $\psi$.
- `conj_eq_inner_basePoints`: suppose that on $U$-points
  $\psi_a(x)=u\,\psi_{\mathrm{id}}(x)\,u^{-1}$ for a point $u$ of $G$
  over $U$, and let $g$ be the base point of $G_U$ that corresponds to $u$.
  Then, on every base point $z$ of $J_U$, the recovered isomorphism followed by
  $\operatorname{Int}(g)$ agrees with the Galois conjugate along $a$. Both
  sides are mapped by `baseChangePointsEquiv`; the left side becomes
  $u\,\psi(w)\,u^{-1}$ by `comp_innerIso_hom` and `constantPoint_self`, the
  right side $\psi_a(w)$ by the first lemma. The test point of $P_0$ is an
  isomorphism onto $U$, so the naturality of $\psi$ reduces both to points
  over $U$, where the hypothesis applies; `MonObj.comp_mul` and
  `GrpObj.comp_inv` move the composition through products and inverses.
- `homConjugate_of_basePoints`: if morphisms out of $J_U$ are determined by
  base points (hypothesis `hext`), the previous lemma gives `HomConjugate`
  between the recovered isomorphism and its Galois conjugate, with the base
  point $g$.
- `baseChangePoints_constantPoint` computes the constant point of $g$ on a
  test scheme $T$: it is $u$ at the test point of $T$, by
  `baseChangePointsEquiv_naturality` and `map_comp_baseChangeTestPoint`.
- `homConjugate_of_compatible`: for local isomorphisms $\psi$ (from $J$ to
  $G$) and $\rho$ (from $P$ to $I$) on the same cover, morphisms $j:P\to J$,
  $i:I\to G$ and a point $g$ of $G$ over $U$ with
  $\rho_a(z)\,i=(a^*g)\,\psi_a(z\,j)\,(a^*g)^{-1}$ for all test points $a$,
  the morphisms $j_U$ followed by $\psi_U$ and $\rho_U$ followed by $i_U$ are
  `HomConjugate`. By `homConjugate_iff_points` it suffices to compare them on
  points over every $T\to U$; after `baseChangePointsEquiv`,
  `baseChangePoints_constantPoint`, `toBaseChangeIso_hom_points` and
  `baseChangePointsEquiv_comp` this is the hypothesis at the test point of
  $T$. No geometric input is used.

## The algebraic closure

The second part takes $S=\operatorname{Spec}F$ and the cover
$U=\operatorname{Spec}\bar F$ of the inner identification (`cover`).

- `toFun_galois` turns the `inner` field of `InnerIdentification` at
  $\sigma\in\operatorname{Gal}(\bar F/F)$, stated with
  `Lie.affineMap`, into the hypothesis of `conj_eq_inner_basePoints` for the
  automorphism $\operatorname{Spec}\sigma$: on $\bar F$-points,
  $\psi_{\operatorname{Spec}\sigma}(x)=u\,\psi_{\mathrm{id}}(x)\,u^{-1}$.
  It writes $x$ as the transport along $\sigma$ of its transport along
  $\sigma^{-1}$ and uses the naturality of $\psi$.
- `hom_ext_cover` restates `hom_ext_rationalPoints` over the base of the
  cover: morphisms from a reduced scheme locally of finite type over
  $\bar F$ to a separated one are determined by their $\bar F$-points.
- `isInnerGeometric` proves the first conclusion. For each $\sigma$ it
  applies `homConjugate_of_basePoints` with the point $u$ given by
  `e.inner σ` and the automorphism `galoisBaseMap` of
  $\operatorname{Spec}\bar F$. The base change of $J$ is smooth (smoothness
  of $J$ is part of `IsConnectedReductive`), hence locally of finite type and,
  by `isReduced_of_smooth_over_field`, reduced; the base change of $G$ is
  affine over $\bar F$, hence separated. So `hom_ext_cover` supplies `hext`.
  Matching the goal with the general lemma takes more than the default
  elaboration budget, and the proof raises `maxHeartbeats` to 400000.
- `geometricTwist` combines `isInnerGeometric` with
  `homConjugate_of_compatible`, applied to `e.ψ`, `r.ψ`, `j`, `i` and $g$,
  whose hypothesis is exactly the test-wise compatibility in the statement.
