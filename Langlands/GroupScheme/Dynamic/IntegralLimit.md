# Integral points of a dynamic parabolic have integral limits: proof

This module proves `Langlands.GroupScheme.Dynamic.integralLimit :
IntegralLimitStatement`, stated in
`Langlands/GroupScheme/Dynamic/IntegralLimitStatement.lean`: for an integral
model $M$ over a domain $R$ with fraction field $K$ and a cocharacter $\chi$ of
$M$ with generic fibre $\lambda$, the limit $\lim_{t\to 0}\lambda(t)\,g\,\lambda(t)^{-1}$
of an integral point $g \in M(R)$, when it exists in $G(K)$, is again integral.
On the way it proves an extension principle for orbit maps into affine schemes
and two facts about Laurent polynomials.

## Laurent polynomials (namespace `Langlands.GroupScheme.AffineLine`)

- `coeff_toLaurent_trunc`: the coefficient of `toLaurent (trunc p)` in degree
  $n$ is that of $p$ when $n \ge 0$ and $0$ otherwise (`trunc` is Mathlib's
  truncation $A[t,t^{-1}] \to A[t]$). Proof by induction on $p$ through sums
  and monomials $C(r)\,T^m$.
- `toLaurent_trunc_eq_of_coeff`: if the coefficients of $p$ in negative degrees
  vanish, then `toLaurent (trunc p) = p`, so $p$ comes from $A[t]$.
- `toLaurent_trunc_eq_of_map`: let $\psi : A' \to A$ be injective. If the image
  of $p \in A'[t,t^{-1}]$ under $\psi$ is a polynomial $q \in A[t]$, then $p$
  comes from $A'[t]$. This is $A'[t,t^{-1}] \cap A[t] = A'[t]$ inside
  $A[t,t^{-1}]$: the negative coefficients of $\psi(p)$ vanish, and $\psi$ is
  injective.

## The extension principle

`exists_extension_of_injective`: let $\psi : A' \to A$ be an injective
homomorphism of commutative rings and $Q$ a scheme over $\operatorname{Spec} A'$
whose structure morphism is affine. Let
$o : \operatorname{Spec} A' \times \mathbb G_{m} \to Q$ be a morphism over
$\operatorname{Spec} A'$, and suppose that its restriction to
$\operatorname{Spec} A \times \mathbb G_m$ extends to a morphism
$e' : \operatorname{Spec} A \times \mathbb A^1 \to Q$. Then $o$ extends to
$\operatorname{Spec} A' \times \mathbb A^1 \to Q$.

The proof uses the identifications of
`Langlands/GroupScheme/Dynamic/AffineExtension.lean`: `laurentPoint`
($\operatorname{Spec} A'[t,t^{-1}] \to \operatorname{Spec} A' \times \mathbb G_m$),
`polynomialPoint` and its inverse `polynomialPointInv`
($\operatorname{Spec} A'[t] \cong \operatorname{Spec} A' \times \mathbb A^1$),
the naturality `laurentPoint_comp_whiskerRight` along
$\operatorname{Spec} A \to \operatorname{Spec} A'$, and
`whiskerLeft_comp_of_laurentInclusion`, which turns an extension along
$\operatorname{Spec} A'[t,t^{-1}] \subseteq \operatorname{Spec} A'[t]$ into an
orbit extension. Since $Q$ is affine (`isAffine_of_isAffineHom`), write it as
$\operatorname{Spec} B$ through `Q.left.isoSpec`. The morphism `laurentPoint ≫ o`
is then a ring map $\varphi : B \to A'[t,t^{-1}]$, and `polynomialPoint ≫ e'` is
a ring map $B \to A[t]$. The two are compatible in $A[t,t^{-1}]$, so every
$\varphi(s)$ lies in the image of $A'[t]$ by `toLaurent_trunc_eq_of_map`.
Restricting the codomain and inverting the injective map $A'[t] \to A'[t,t^{-1}]$
(`RingEquiv.ofLeftInverse` with `leftInverse_trunc_toLaurent`) gives
$\varphi' : B \to A'[t]$. Then $\operatorname{Spec}\varphi'$ is a morphism over
$\operatorname{Spec} A'$, which is checked on rings after composing with the
injective map to $A'[t,t^{-1}]$, and it restricts to `laurentPoint ≫ o`.

## The integral limit

`integralLimit` writes $g$ as the image of an $R$-point $x$ of $M$ and moves
the hypothesis `HasLimit lam g l` to the generic fibre of $M$ through
`M.genericIso.inv` (`HasLimit.comp_hom`). Then `hasLimit_baseChange_iff` and
`HasLimit.comp` read it as a limit of the point
$\operatorname{Spec} K \to \operatorname{Spec} R \xrightarrow{x} M$ over
$\operatorname{Spec} R$. Its orbit extension is the morphism $e'$ of the
extension principle for $\psi = $ `algebraMap R K`, which is injective because
$K$ is the fraction field (`IsFractionRing.injective`), and $Q = M$. This gives
an extension $e$ of the orbit of $x$ over $\mathbb A^1_R$. Its value at zero,
`evalZero e`, is an $R$-point. Restricted to $\operatorname{Spec} K$ it is a
limit of the same point, so it equals the given one by uniqueness of limits in
the separated scheme $M$ (`HasLimit.unique`). Mapping back through
`M.genericIso` shows that the image of `evalZero e` in $G(K)$ is $l$.

Only the affineness of $M$ and the injectivity of $R \to K$ are used. Flatness
and finite type are not.
