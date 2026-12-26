# Proof of the stable image criterion

`stableImage` proves `StableImageStatement` in its full universe generality
(parameters `u v w y z`, as in the statement): injectivity of
`stableInclusion` and of `stableCoefficient`, the test criterion for the
image of `stableCoefficient`, and unique linear lifting through it.

**Source.** C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

* II.3.5, printed pp. 285–286 (PDF pp. 313–314). On p. 285,
  $\operatorname{Ann}^{\tilde G,st}_{\mathcal O}$ is the intersection of
  $\operatorname{Ann}^{\tilde G}_{\mathcal O}$ with
  $D^{st}_{g\acute eom}(\mathcal O)\otimes\operatorname{Mes}(M(F))^*$, and
  $\sigma^{\tilde G}_J$ is defined by the recursion (1) with values in
  $U_J\otimes(D_{g\acute eom}(\mathcal O)\otimes\operatorname{Mes}(M(F))^*)
  /\operatorname{Ann}^{\tilde G}_{\mathcal O}$. The proposition on p. 286
  asserts that $\sigma^{\tilde G}_J$ takes its values in
  $U_J\otimes(D^{st}_{g\acute eom}(\mathcal O)\otimes\operatorname{Mes}(M(F))^*)
  /\operatorname{Ann}^{\tilde G,st}_{\mathcal O}$.
* III.7.6(i), printed pp. 405–406 (PDF pp. 432–433), restates this
  proposition and proves it by the descent argument of III.7.4.

`StableImageStatement` is a derived linear algebra statement: it reads
"takes its values in the stable quotient" as membership in the range of
`stableCoefficient`, the map
$U_J\otimes(D^{st}/\operatorname{Ann}^{st})\to U_J\otimes(D/\operatorname{Ann})$
induced by inclusion, and characterizes that range by tests. The proof below
uses only duality and exactness over $\mathbb C$; it does not follow the
descent of III.7.6 and says nothing about `sigmaJ` itself.

**Normalization.** As in II.3.5, Haar measures are fixed, so the factor
$\operatorname{Mes}(M(F))^*$ is absorbed into the Haar coordinates of the
test space `A.Q`, and distributions are the elements of `Dist A`, the dual
of `A.Q`. Induction is transposed test restriction with no extra factor:
`orbitalTest p r` pairs a test $t$ with $\delta$ in `geometricAt A p` by
$\delta(r\,t)$, and `orbitalAnn p r` is its kernel. The stable fibre
`stableFibre p s` is `geometricAt A p ⊓ stableDual A s`, and `stableAnn`
is the inverse image of `orbitalAnn p r` under `forgetStable`, which is
the intersection defining $\operatorname{Ann}^{\tilde G,st}_{\mathcal O}$.

## Injectivity of the stable inclusion

`stableInclusion_injective`. The kernel of the map of quotients
`Submodule.mapQ` is the image under the quotient map of the inverse image
of `orbitalAnn p r` under `forgetStable`. That inverse image is
`stableAnn p s r` by definition, so the kernel is zero.

## The scalar obstruction

Let $P$ be `vanishing A p ⊔ stableKernel A s`, the sum of the tests
vanishing along the filter and the joint kernel of the stable rows.
`stableFibre_eq_annihilator` gives $\texttt{stableFibre}\ p\ s=P^\perp$,
by `Submodule.dualAnnihilator_sup_eq`, since `geometricAt A p` and
`stableDual A s` are the annihilators of the two summands.

Put $M=r^{-1}(P)$. The private map `restrictedEvaluation` sends a class
of the ordinary quotient to its evaluation on all tests
(`evaluateQuotient`), restricted to $M$, in $M^*$. The private lemma
`stable_exact` shows that `stableInclusion` followed by this map is exact
at the ordinary quotient.

* If the class of $\delta$ evaluates to zero on $M$, then $\delta$ kills
  $\operatorname{im}r\cap P$. By `Subspace.dualAnnihilator_inf_eq`,
  $$
   (\operatorname{im}r\cap P)^\perp=(\operatorname{im}r)^\perp+P^\perp,
  $$
  so $\delta=a+b$ with $a$ killing $\operatorname{im}r$ and $b\in P^\perp$.
  Then $b$ lies in `stableFibre p s`, and $b(r\,t)=\delta(r\,t)$ for every
  test $t$, so the difference of $b$ and $\delta$ lies in `orbitalAnn p r`
  and the class of $b$ in the stable quotient maps to the class of
  $\delta$.
* Conversely, every $b\in P^\perp$ kills $r(M)\subseteq P$, so the image
  of `stableInclusion` evaluates to zero on $M$.

## Coefficients and linear lifts

Since $V$ is flat over $\mathbb C$, tensoring on the left with $V$ keeps
`stableInclusion` injective (`Module.Flat.lTensor_preserves_injective_linearMap`),
which is the injectivity of `stableCoefficient`, and keeps the sequence
above exact (`Module.Flat.lTensor_exact`). So $x$ lies in the range of
`stableCoefficient` if and only if the tensored restricted evaluation
kills $x$.

The private lemma `restrictedEvaluation_zero_iff` identifies this kernel
with the test condition. Commutation of the tensor factors followed by
`dualTensorHom` maps $V\otimes M^*$ into $\operatorname{Hom}(M,V)$, and
the map is injective because $V$ is finite-dimensional
(`dualTensorHom_bijective_of_finite_projective_right`). Its composite with
the tensored restricted evaluation sends $x$ to the restriction of
`testCoefficient V (orbitalTest p r) x` to $M$; this is checked on simple
tensors and extended by additivity (`TensorProduct.inductionOn`). Hence the
tensored restricted evaluation kills $x$ exactly when
`testCoefficient V (orbitalTest p r) x t = 0` for every $t$ with
$r\,t\in P$. Combining the two equivalences gives
`mem_stableCoefficient_range`, the test criterion of the statement.

Finally, let $\sigma:D\to V\otimes(\texttt{geometricAt}\ A\ p/
\texttt{orbitalAnn}\ p\ r)$ be linear. If each value of $\sigma$ satisfies
the test condition, then each lies in the range of `stableCoefficient`;
restricting the codomain of $\sigma$ to that range and composing with the
inverse of the linear equivalence `LinearEquiv.ofInjective` onto the range
gives a linear $\tau$ with `(stableCoefficient p s r V).comp τ = σ`.
Injectivity of `stableCoefficient` makes $\tau$ unique. Conversely, if such
a $\tau$ exists, each $\sigma(\delta)=\texttt{stableCoefficient}(\tau\,\delta)$
lies in the range and so satisfies the test condition.
