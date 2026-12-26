# Constructing periodic representatives from a toral Frobenius product

The module proves
[`DiagramWeylCompletedStatement`](DiagramWeylCompleted.md) as the theorem
`diagramWeylCompleted`. Here $F$ is the local field, $K$ =
`SeparableClosure F`, $E$ = `inertiaFixedField F` (the maximal unramified
extension inside $K$), $L$ = `CompletedField F` (its completion),
$\sigma$ = `diagramFrobenius F`, and $t\colon T\to H$ is the maximal torus with
intersected model $Q$ of the torus inside the model $M$ of $H$. Further,
$U=t(T(K))$, $n$ is an unramified integral point normalizing $U$, and, for some
$d>0$, the Frobenius product
$P=(n\,\sigma(n)\cdots\sigma^{d-1}(n))^{-1}$ lies in $U$. Twisted products are
`UnramifiedUnitLangProof.twistedProduct` (the iterate
$x\mapsto(g\cdot x)\,a$ applied to $1$).

The proof uses the integral Lang equation over the completion
(`Ngo.Counting.completedLang`) for the torus model $Q$ to correct $n$. It then
descends the corrected point to $E$ by the comparison
`Ngo.Counting.completedPoints` between inertia-fixed points over $K$ and periodic
points over $L$. No normalizer of the torus over $L$ is needed. Only the
commutativity of $T$ is used, inside $H(\Omega)$ for an algebraic closure
$\Omega$ of $L$.

## Auxiliary results

- The following identities hold for a group acted on by automorphisms.
  - For the twisted conjugate $m=u^{-1}n\,(g\cdot u)$, `twistedProduct_conj`
    computes the twisted product of $m^{-1}$ of length $k$ as
    $(g^k\cdot u)^{-1}\,\mathrm{twistedProduct}(g,n^{-1},k)\,u$.
  - `twistedProduct_conj_eq_one` says that if $g^d\cdot u=P\,u$ with $P$ the
    twisted product of $n^{-1}$ of length $d$, then the twisted product of
    $(u^{-1}n\,(g\cdot u))^{-1}$ of length $d$ is $1$.
  - `smul_pow_eq_of_twistedProduct` shows that a trivial twisted product of
    length $d$ makes the defect fixed by $g^d$.
  - `inv_pow_smul_eq` passes from $g^d$ to $g^{-d}$.
- The lemma `conj_eq_of_map` applies to an injective homomorphism $\Phi$ with
  $\Phi(c)=\alpha^{-1}\Phi(n)\beta$. Suppose that $\alpha$, $\beta$, $\Phi(z)$ and
  $\Phi(nzn^{-1})$ lie in one commutative subgroup. Then
  $czc^{-1}=nzn^{-1}$.
- The next lemmas compare points of affine group schemes across coefficient rings.
  - `affinePointMap_comm` shows that two factorizations of a coefficient map
    induce the same map on points.
  - `affinePointMap_injective` proves injectivity on points for injective
    coefficient maps.
  - `affinePointsTarget_affinePointMap` and `affinePointsTarget_smul` show
    that homomorphisms commute with coefficient maps and with coefficient
    automorphisms.
  - `affinePointMap_smul` gives equivariance for intertwining coefficient maps.
  - `baseChangeCoeffEquiv_rationalConjugate_iterate`,
    `baseChangeCoeffEquiv_symm_map` and `baseChangeCoeffEquiv_symm_smul`
    relate `rationalConjugate` and `baseChangeCoeffEquiv`. For naturality of conjugation
    under group homomorphisms, see
    [`TensorTorusPoints.rationalConjugate_map`](../../GroupScheme/Rational/TensorTorusPoints.md).
- The proof uses `baseChangeValued_integralPoints_eq_comap` from
  [`IntegralFixedCosetDescentProof`](IntegralFixedCosetDescentProof.md). After extending
  the valued coefficients, the integral points of the source of a closed embedding
  of integral models are the preimage of the integral points of the target.
- `completed_integer_iff_isIntegral` and `completed_integral_iff` show that a point over
  $E$ has integral coordinates for $M$ exactly when its image over $L$, under
  the embedding $j\colon E\to L$ from `completedPoints`, is an integral point of
  the base change of $M$ to $\mathcal O_L$.

## Proof of `diagramWeylCompleted`

1. **Frobenius elements.** `completedPoints` supplies a lift $\mathrm{Fr}$ of
   geometric Frobenius and the embedding $j\colon E\to L$. It also gives, for
   $H$, an injective homomorphism $J$ from the inertia-fixed points of $H(K)$
   to $H(L)$. Its image is the set of points periodic under $\tau$ =
   `completedFieldAut F (Fr.restrictNormal E)`, and every inertia-fixed point $a$
   comes from a point over $E$ with images $a$ in $H(K)$ and $J(a)$ in
   $H(L)$. By `AlgEquiv.restrict_liftNormal`, $\gamma=\sigma|_E$ is the
   arithmetic Frobenius of $E$ chosen in `exists_fixedField_arithmeticFrobenius`.
   Hence $\tau'$ = `completedFieldAut F γ` is
   `completedFieldArithmeticFrobenius F`, and `completedLang` gives
   $\tau=\tau'^{-1}$.
2. **Equivariant comparisons.** Let $i_K$ and $i_L$ be the coefficient maps
   along $E\subset K$ and $j$. Then $i_K(\gamma x)=\sigma\, i_K(x)$ and
   $i_L(\gamma x)=\tau'\, i_L(x)$ (`affinePointMap_smul`, using
   `AlgEquiv.restrictNormal_commutes` and `completedFieldAut_coe`).
3. **Descent of the product.** Write $n=i_K(n_E)$ with $n_E$ integral over $E$.
   By `map_twistedProduct`, $P=i_K(P_E)$, where $P_E$ is the twisted product of
   $n_E^{-1}$ for $\gamma$. Since $P\in U$ lies in the unramified integral
   subgroup, the intersected model gives $P=t(x)$ with $x$ in the unramified
   integral subgroup of $Q$. So $x=i_K(x_E)$ with $x_E$ integral, and
   $t(x_E)=P_E$ by injectivity of $i_K$.
4. **Lang over $\mathcal O_L$.** Let $x_L=i_L(x_E)$, which is integral by
   `completed_integral_iff`. `completedLang` for $Q$ with defect $x_L$ gives an
   integral $b$ with $x_L\,\tau^d(b)=b$. Put $w$ for $b$ in $T(L)$ and
   $u=\tau'^{-d}w$. Then $\tau'^d u=x_L u$, and $u=x_L^{-1}w$ is integral.
5. **The corrected point.** In $H(L)$ put $n_L=i_L(n_E)$ and
   $m=t(u)^{-1}\,n_L\,\tau'(t(u))$. Then $\tau'^d\,t(u)=i_L(P_E)\,t(u)$, and
   $i_L(P_E)$ is the twisted product of $n_L^{-1}$ for $\tau'$. So
   `twistedProduct_conj_eq_one` makes the twisted product of $m^{-1}$ of
   length $d$ trivial. Hence $\tau'^d m=m$, and $m$ is periodic for $\tau$.
   All three factors of $m$ are integral. The closed embedding of models gives
   integrality of $t(u)$ and its inverse, `completed_integral_iff` gives that
   of $n_L$, and $\tau'(t(u))$ is integral by
   `mem_baseChange_integralPoints_rationalConjugate_iff` with
   `completedFieldAut_integer`.
6. **Descent of the corrected point.** By the periodic-point description,
   $m=J(a)$, and $a$ comes from a point $c_E$ over $E$ with $i_L(c_E)=m$. Put
   $c=i_K(c_E)$.
   - $c$ is unramified integral by `completed_integral_iff`.
   - $i_L$ is injective and carries the twisted product of $c_E^{-1}$ of
     length $d$ for $\gamma$ to that of $m^{-1}$ for $\tau'$, which is $1$. So
     that twisted product is $1$, and applying $i_K$ gives the periodic defect
     of $c^{-1}$ for $\sigma$ with period $d$.
7. **Conjugation.** Let $\Omega$ be the algebraic closure of $L$ and
   $\iota_L\colon L\to\Omega$ the inclusion. Make $\Omega$ an $E$-algebra
   through $\iota_L\circ j$, and let $\iota_K\colon K\to\Omega$ be an
   $E$-embedding supplied by `IsAlgClosed.lift` since $K$ is algebraic over $E$. Then
   $\iota_K\circ(E\subset K)=\iota_L\circ j$, so the induced maps
   $\Phi_K,\Phi_L$ on points satisfy $\Phi_K i_K=\Phi_L i_L$. Moreover
   $\Phi_K$ is injective, and
   $\Phi_K(c)=\Phi_L(t(u))^{-1}\,\Phi_K(n)\,\Phi_L(t(\tau' u))$. Let $z=t(y)\in U$.
   The elements $\Phi_L(t(u))$, $\Phi_L(t(\tau'u))$ and $\Phi_K(z)$ lie in the
   image $S$ of $T(\Omega)$, which is commutative. So does $\Phi_K(nzn^{-1})$,
   because $nzn^{-1}\in U$ ($n$ normalizes $U$). Then `conj_eq_of_map` gives
   $czc^{-1}=nzn^{-1}$.
