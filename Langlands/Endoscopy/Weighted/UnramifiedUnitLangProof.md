# Proof of the integral Frobenius equations at finite unramified levels

`Langlands.Endoscopy.Weighted.unramifiedUnitLang` proves
[`UnramifiedUnitLangStatement`](UnramifiedUnitLang.md) at every universe level.
The element $\sigma$ is a lift of the arithmetic Frobenius to the separable
closure. Its two properties used below are: its powers realise every Galois
automorphism on each finite unramified level, and some unramified root of unity
sees its exact order. The Lang direction follows the route sketched on the
statement page. On a finite cyclic unramified level the defect gives a cocycle,
and the Library's integral cocycle vanishing
(`localUnramifiedIntegralCocycleVanishing`, the local unramified case of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Lemma 8.1.4) makes it a
coboundary.

Throughout, $N$ is `inertiaFixedField F`, the maximal unramified extension
inside $F^{\rm sep}$; $q$ is the order of the residue field; and $K$ is
`unramifiedUnit M`. The auxiliary lemmas are in the namespace
`Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof`.

## Twisted products

For a group $\Gamma$ acting on a group $H$ by `MulDistribMulAction`, the
definition `twistedProduct σ a k` is the iterate of $x\mapsto\sigma(x)\,a$
at $1$, that is $\sigma^{k-1}(a)\cdots\sigma(a)\,a$. It is the same
expression as in `PeriodicDefect`, so the two agree definitionally. The
section proves the following elementary rules by induction on the length.

* `twistedProduct_add`: $P_{i+j}=\sigma^i(P_j)\,P_i$.
* `twistedProduct_coboundary`: for $a=\sigma(b)^{-1}b$, $P_k=\sigma^k(b)^{-1}b$.
* `twistedProduct_add_mul`: if $P_n=1$ then $P_{k+nm}=P_k$.
* `twistedProduct_eq_of_pow_eq`: suppose $P_n=1$ and $n$ divides every $l$
  with $\sigma^l=1$. Then $\sigma^i=\sigma^j$ implies $P_i=P_j$. Indeed, for
  $i\le j$ write $j=i+l$; then $\sigma^l=1$, so $n\mid l$, and the previous
  rule applies.
* `map_twistedProduct`: equivariant group homomorphisms carry twisted
  products to twisted products.
* `twistedProduct_mem`: a subgroup stable under $\sigma$ that contains $a$
  contains every $P_k$.
* `twistedProduct_cocycle`: let $s$ generate $\Gamma$ through chosen exponents
  $k(g)$ with $s^{k(g)}=g$, and suppose the hypotheses of
  `twistedProduct_eq_of_pow_eq` hold. Then $c(g)=P_{k(g)}^{-1}$ satisfies
  $c(gh)=c(g)\,g(c(h))$. This holds because $s^{k(gh)}=s^{k(g)+k(h)}$ and
  because of the rule for $P_{i+j}$.

## Points defined over intermediate fields

A geometric point $x\in G(F^{\rm sep})$ is `DefinedOver E` when all its
coordinates `GaloisPoint.coordinates` lie in the intermediate field $E$.

* `coordinates_affinePointMap`: the coordinates of the image of a point under
  a coefficient map are the images of its coordinates (from
  `affinePointEvaluation_map`).
* `definedOver_affinePointMap` and `exists_affinePointMap_eq_of_definedOver`:
  a geometric point is defined over $E$ exactly when it comes from a point of
  $G(E)$. For the second, restrict the coordinate homomorphism to $E$ and use
  the bijection `GaloisPoint.coordinates`.
* `smul_eq_smul_of_definedOver`: two Galois elements that agree on $E$ act in
  the same way on points defined over $E$ (`GaloisPoint.coordinates_conjugate`).
* `hasIntegralCoordinates_affinePointMap_iff`: integrality of the model
  coordinates of a point of $G(E)$ can be tested in $F^{\rm sep}$, because
  $E\to F^{\rm sep}$ is injective (`isIntegral_algHom_iff`).
* `mem_unramifiedUnit_iff`: $x\in K$ exactly when $x$ has integral model
  coordinates and is defined over $N$. This follows from
  `IntegralModel.mem_baseChangeUnramified_integralPoints_iff` and the two
  lemmas above.
* `exists_finite_definedOver`: every $x\in K$ is defined over a finite Galois
  extension $E\subseteq N$ of $F$, by
  `GaloisPoint.exists_finiteUnramified_definition`.
* `smul_mem_unramifiedUnit`: $K$ is Galois stable. Integrality passes through
  $\tau$ by `IsIntegral.map`, and $\tau$ preserves $N$
  (`AlgEquiv.restrictNormal_commutes`).
* `connectedSpace_specialFibre`: the special fibre of a reductive model is
  connected. It is geometrically connected
  (`hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected`), hence
  connected (`hasConnectedSpecialFibre_of_geometricallyConnected`), once the
  base map `Spec.algebraMap 𝒪[F] 𝓀[F]` is identified with
  `IntegralModel.residueBaseMap`.

## The lifted Frobenius

`exists_fixedField_arithmeticFrobenius` supplies an automorphism $\varphi$ of
$N$ over $F$. It acts as the $q$-th power on residues of the integers of $N$,
and its integer powers approximate every automorphism of $N$ on each finite
subextension. The proof takes $\sigma=$ `φ.liftNormal (SeparableClosure F)`.

* `exists_zpow_eq_on`: for every finite $E\subseteq N$ and every
  $\tau\in\Gamma$, some $\sigma^m$ with $m\in\mathbb Z$ agrees with $\tau$ on
  $E$. Apply the approximation property of $\varphi$ to the image of $E$ in
  $N$ (`IntermediateField.restrict`) and to $\tau|_N$. Then $\sigma$ restricts
  to $\varphi$ on $N$ (`AlgEquiv.restrict_liftNormal`), and `zpow_apply_coe`
  computes $\sigma^m$ on $N$ through restriction.
* `exists_pow_restrictNormal_eq`: on a finite Galois $E\subseteq N$, every
  $g\in{\rm Gal}(E/F)$ equals $(\sigma|_E)^k$ for some $k\in\mathbb N$. The
  previous lemma applied to a lift of $g$ puts $g$ in the cyclic subgroup
  generated by $\sigma|_E$. In a finite group, integer powers can be replaced
  by natural ones (`IsOfFinOrder.mem_powers_iff_mem_zpowers`).
* `pow_apply_eq_of_restrictNormal_pow_eq`: if $(\sigma|_E)^k=\tau|_E$, then
  $\sigma^k$ and $\tau$ agree on $E$.
* `exists_root_frobenius`: for every $n>0$ there is $\zeta\in N$ such that
  $\sigma^k(\zeta)=\zeta$ only when $n\mid k$. Take $\zeta$ a primitive
  $m$-th root of unity, $m=q^n-1$. It exists because $F$ has characteristic
  zero (`HasEnoughRootsOfUnity.exists_isPrimitiveRoot`). Since the residue
  characteristic divides $q$, it does not divide $m$, so $m$ is a unit in the
  integers of $N$ (`isUnit_natCast_fixedFieldIntegers`). Hence $\zeta$ lies
  in $N$ (`mem_inertiaFixedField_of_pow_eq_one`) and is integral. Both
  $\varphi(\zeta)$ and $\zeta^q$ are $m$-th roots of unity with the same
  residue. By `fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq` they are
  equal, so $\sigma^k(\zeta)=\zeta^{q^k}$. If this equals $\zeta$, then
  $m\mid q^k-1$. Then
  $q^{\gcd(n,k)}-1=\gcd(q^n-1,q^k-1)=q^n-1$
  (`Nat.pow_sub_one_gcd_pow_sub_one`), so $\gcd(n,k)=n$ and $n\mid k$.

## The main theorem

Let $G$ be connected reductive with reductive model $\mathcal M$. Then $G$ is
affine and smooth, so it is locally of finite type.

**Rational points.** `IntegralModel.integralPoints_eq_comap_baseChangeUnramified`
describes $\mathcal M(\mathcal O_F)$ as the inverse image of the unramified
integral subgroup in $G(N)$. Two facts then give the equality with the inverse
image of $K$ under $j$. First, the inclusion $G(N)\to G(F^{\rm sep})$
(`GaloisPoint.relativeExtend_extend`, `baseChangeCoeffEquiv_rationalExtend`)
composed with rational extension is $j$. Second, this inclusion is injective
(`GaloisPoint.relativeExtend_injective`).

**Periods and conjugates.** Let $x\in K$ and choose a finite Galois
$E\subseteq N$ over which $x$ is defined (`exists_finite_definedOver`). With
$d=|{\rm Gal}(E/F)|$, $(\sigma|_E)^d=1$. So $\sigma^d$ fixes $E$ pointwise and
$\sigma^d(x)=x$ (`smul_eq_smul_of_definedOver`). For $\tau\in\Gamma$,
$\tau(x)\in K$ by `smul_mem_unramifiedUnit`. Moreover
`exists_pow_restrictNormal_eq` gives $k$ with $(\sigma|_E)^k=\tau|_E$, hence
$\tau(x)=\sigma^k(x)$.

**Coboundaries are periodic.** If $a=\sigma(b)^{-1}b$ with $b\in K$, choose a
period $n$ of $b$. Then $P_n=\sigma^n(b)^{-1}b=1$ by
`twistedProduct_coboundary`.

**Periodic defects are coboundaries.** Let $a\in K$ with $P_n=1$, $n>0$. Take
$E$ finite Galois in $N$ with $a$ defined over $E$, and $\zeta$ from
`exists_root_frobenius`. `GaloisCocycle.exists_finiteDimensional_isGalois_between`
gives a finite Galois $E'$ with $E(\zeta)\subseteq E'\subseteq N$. Let
$a'\in G(E')$ be the point with image $a$, and let $s=\sigma|_{E'}$, a
generator of ${\rm Gal}(E'/F)$ by `exists_pow_restrictNormal_eq`. Several
facts follow.

* The inclusion $\iota:G(E')\to G(F^{\rm sep})$ is injective and satisfies
  $\iota(s\,y)=\sigma\,\iota(y)$ (`GaloisPoint.relativeExtend_conjugate`). By
  `map_twistedProduct`, $\iota$ carries the twisted products of $a'$ along
  $s$ to those of $a$, so $P_n(s,a')=1$.
* If $s^l=1$ then $\sigma^l$ fixes $\zeta\in E'$, so $n\mid l$.
* Choosing exponents $k(g)$ with $s^{k(g)}=g$, `twistedProduct_cocycle` makes
  $c(g)=P_{k(g)}(s,a')^{-1}$ a cocycle of ${\rm Gal}(E'/F)$ with values in
  $G(E')$.
* Its values are integral: $\iota(c(g))=P_{k(g)}(\sigma,a)^{-1}$ lies in $K$
  by `twistedProduct_mem` and `smul_mem_unramifiedUnit`, and
  `mem_unramifiedUnit_iff` and `hasIntegralCoordinates_affinePointMap_iff`
  bring integrality back to $E'$.

`localUnramifiedIntegralCocycleVanishing` applies, with smoothness of
$\mathcal M$ and `connectedSpace_specialFibre`. It gives an integral
$f\in G(E')$ with $c(g)=f\,g(f)^{-1}$ for all $g$. Since $s^{k(s)}=s^1$,
`twistedProduct_eq_of_pow_eq` gives $P_{k(s)}=P_1=a'$. Hence
$a'^{-1}=f\,s(f)^{-1}$, that is, $a'=s(f)\,f^{-1}$. The point
$b=\iota(f^{-1})$ lies in $K$ by `mem_unramifiedUnit_iff`. It satisfies
$\sigma(b)^{-1}b=\sigma(\iota f)\,\iota(f)^{-1}=\iota(a')=a$.

The main theorem elaborates under a raised but finite heartbeat limit
(`set_option maxHeartbeats 1000000`). The proof uses only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`.
