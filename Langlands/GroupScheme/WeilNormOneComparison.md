# Comparing Weil restrictions of norm-one groups

`Langlands.GroupScheme.weilNormOneComparison` proves
`WeilNormOneComparisonStatement`. It derives a comparison of group functors from
`Langlands.CentralSimple.relativeNormComparison`. Let $A$ and $B$ be central
simple algebras of the same degree over the finite separable extension $E/k$.
Fix an isomorphism $e$ over the algebraically closed field $\Omega$ preserving
the copy of $E$ in the tensor products over $k$.

For $f\colon\Omega\to R$, `extendHom` uses `AlgHom.liftEquiv` to send
$1\otimes a$ to the image of $e(1\otimes a)$ under change of coefficients by
$f$. Applying this construction to the inverse gives the inverse map. The
proof checks the inverse identities and naturality on tensors. By relative
norm preservation the resulting equivalence on units restricts to an
equivalence of relative norm kernels.

For a test scheme $Z$ over $k$, take $R$ to be its algebra of global sections.
A map $Z\to\operatorname{Spec}\Omega$ gives the coefficient map $f$.
`AffineWeil.testPointsEquiv`, `normOneAffinePointsEquiv` and the tensor
reassociation `UnitaryPoints.tensorEquiv` identify the points of the Weil
restriction with the kernel just used. Naturality gives the local group
isomorphism. For an affine test scheme the comparison
`Corepresented.pointsEquiv_eq_affinePointsEquiv` transports the points along
the affine sections isomorphism. Cancelling that isomorphism on tensors gives
the required formula over the original test algebra.

Finally, for $\sigma\in\operatorname{Aut}_k(\Omega)$, extending $e$ along
$\sigma$ again preserves $E$. The relative norm comparison gives a norm-one
unit $g$ of $\Omega\otimes_k A$ whose conjugation followed by $e$ gives this
second isomorphism. `extend_conj` transports the identity along $f$ and
`pullback_unit` identifies the transported unit with the pullback of the
corresponding group point. This gives the stated discrepancy on every $Z$.
