# Galois transport of pinned simple lifts

Let $M/F$ be affine and locally of finite type, $K/F$ a field extension,
and $P$ a `GaloisPinningData` whose split pinning $p$ on $M_K$ has an
affine torus. Fix integral scales $c$ on the simple roots and root maps
`r : KostantRootMaps p c`. For a simple root $a$, the pinned simple lift
`r.simpleLift a` (from `KostantCorrection`) is
$$
 n_a=u_a(1)\,v_a(-1)\,u_a(1),
$$
where $u_a$ is `r.pos a` and $v_a$ is `r.neg a`, the positive and negative
root maps $\mathbb G_a\to M_K$.

The main theorem `KostantGalois.point_simpleLift` concerns
$\sigma\in\operatorname{Aut}_F K$ satisfying
`KostantGalois.PreservesPinning σ P`. Assume the order of the Weyl group
is invertible in $K$, and that $c_a=c_b$ whenever the bijection
`(P.galoisAction σ).indexEquiv` sends $a$ to $b$. Then for such $a$ and $b$,
coefficient transport `KostantGalois.point σ` carries $n_a$ to $n_b$.
Since `point σ` is multiplicative (`point_mul`), it is enough to show that
transport carries $u_a(t)$ to $u_b(\sigma t)$ and $v_a(t)$ to $v_b(\sigma t)$;
the coefficients $\pm1$ are fixed by $\sigma$. This is the pinning
compatibility of Kostant's construction in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§1.2–1.3. The calculations below are made for the
scheme pullback model of the split group.

## Uniqueness of equivariant root lines

The section `Line` works over a field $k$, with a torus $T$, a morphism
$i:T\to G$ and a character $\chi$ with $\langle\chi,\nu\rangle=2$ for some
cocharacter $\nu$.

* `charValue_cocharacter`: the value of $\chi$ on $\nu(g)$ is
  $g^{\langle\chi,\nu\rangle}$.
* `exists_scaleHom_of_equivariant`: an endomorphism $q$ of $\mathbb G_a$
  with $q(\chi(t)c)=\chi(t)q(c)$ is multiplication by a scalar. Over the
  Laurent polynomial algebra $k[T^{\pm1}]$, take the torus point
  $t=\nu(T)$. By the previous lemma $\chi(t)=T^2$, so
  $q(T^2)=T^2q(1)$. By naturality $q(1)$ is a scalar $s\in k$. Then
  `NaturalLine.Operation.eq_mul_of_laurent` shows that the natural
  operation of $q$ is multiplication by $s$.
* `eq_of_isTorusEquivariant` (and `eq_of_isTorusEquivariant'` with
  coefficients in $k$): suppose an equivariant line $w$ of weight $\chi$
  represents the root subgroup `RelativeRoot.subgroup i χ`. Then two
  equivariant lines $f,g$ of weight $\chi$ with the same derivative at
  $\varepsilon$ are equal. Each lands in the root subgroup
  (`MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant`). So it
  factors as $q\circ w$ by `IsRepresentedBy.liftOfLE`. Since $w$ is a
  monomorphism, $q$ satisfies the hypothesis of the previous lemma, so
  $f=s\,w$ and $g=s'\,w$. The derivatives are then $s\,dw(\varepsilon)$
  and $s'\,dw(\varepsilon)$. Since $dw$ is injective, $s=s'$.

## The conjugate line

For a line $f:\mathbb G_{a,K}\to M_K$, `lineConjugate σ f` is
`semilinearDescentHom` of $f$ along $\operatorname{Spec}\sigma$. It is
composed with the inverse of the canonical isomorphism
`VectorGroup.baseEndomorphismIso` of the base-changed additive line. Its
basic properties are as follows.

* `lineConjugate_point`: descending a scalar point $z$ of the conjugate
  line gives the point $z$ of $f$ over the conjugated test scheme
  (`VectorGroup.semilinearDescentHom_scalarPoint`).
* `point_simpleRootPoint`: $\sigma(f(t))=f^\sigma(\sigma t)$ for $t\in K$.
  This follows from `VectorGroup.affinePoint_of_scalar_descent` at the
  scalar $\sigma t$ of the twisted test algebra. There, evaluation at
  $\sigma t$ is ordinary evaluation at $t$ followed by $\sigma$
  (`aeval_scalar_twisted`).
* `lineConjugate_derivative`: the derivative of $f^\sigma$ at
  $\varepsilon$ is the semilinear transport
  `Lie.baseChangeGaloisEquiv F K M σ` of the derivative of $f$. The proof
  (`derivative_of_descent`) writes $\varepsilon$ as a scalar point over the
  dual numbers (`gaEpsilon_self_val`) and applies the descent identity
  there.
* `lineConjugate_equivariant`: if $f$ is torus-equivariant of weight
  $\chi$, then $f^\sigma$ is equivariant of weight
  `characterLattice.galoisRepresentation F K P.torus σ χ`. Here the torus
  of $P$ is defined over $F$. The proof (`equivariant_of_descent`) applies
  `VectorGroup.torus_equivariant_of_scalar_descent` to the descent identity.

## Simple roots

Let $a\mapsto b$ under `(P.galoisAction σ).indexEquiv`.

* `galoisRepresentation_root`: the Galois action on characters sends the
  root $\alpha_a$ to $\alpha_b$.
* `coeff_ne_zero`: $c_a\neq0$ in $K$, since $c_a\,du_a(\varepsilon)$ is the
  nonzero pinned vector $X_a$.
* `rootVector_transport`: $\sigma(X_a)=X_b$. This is `PreservesPinning`.
* `lineConjugate_pos`: $u_a^\sigma=u_b$. Both are equivariant of weight
  $\alpha_b$, and $\alpha_b$ pairs to $2$ with the coroot. The positive
  line of `linkedRootParametrization b` represents the root subgroup. The
  derivatives agree: since $c_a=c_b$ and $\sigma$ fixes integers,
  $$
   c_b\,du_a^\sigma(\varepsilon)=\sigma(c_a\,du_a(\varepsilon))
   =\sigma(X_a)=X_b=c_b\,du_b(\varepsilon),
  $$
  and $c_b\neq0$.
* `negative_weight_transport`: $\sigma$ carries the weight space of
  $-\alpha_a$ into that of $-\alpha_b$. This is
  `RelativeRoot.galois_mem_actionWeightSpace` for the conjugation action.
* `corootH_transport`: $\sigma(C_a)=C_b$ for the coroot tangents. The
  pairing of a transported character with the coroot of $b$ equals the
  pairing of the original character with the coroot of $a$
  (`GaloisPinningData.pairing_weightEquiv_coroot`). Then
  `KostantGalois.tangent_character` compares the toral tangents.
* `lineConjugate_neg`: $v_a^\sigma=v_b$. Both are equivariant of weight
  $-\alpha_b$, and the negative line of `linkedRootParametrization b`
  represents the root subgroup. For the derivatives,
  `RationalPinned.negative_bracket` gives $[X_a,dv_a(\varepsilon)]=c_aC_a$.
  Transporting this by the Lie algebra map $\sigma$ gives
  $$
   [X_b,dv_a^\sigma(\varepsilon)]=c_bC_b.
  $$
  The vector $dv_a^\sigma(\varepsilon)$ lies in the weight space of
  $-\alpha_b$. Since the Weyl order and the $c$ are units in $K$,
  `RationalPinned.negative_unique` identifies it with $dv_b(\varepsilon)$.

Finally `point_simpleLift` combines `point_mul`, `point_simpleRootPoint`,
`lineConjugate_pos` and `lineConjugate_neg`.
