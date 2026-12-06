# Adelic action with the inverse split central character

Kottwitz (1992), §§3–4, uses a real test transforming by \(\chi\)
and a spectral action transforming by \(\chi^{-1}\) on the positive
split centre. In the product \(G(\mathbb R)\times G(\mathbb A_f)\),
write \(r_\infty(a)\) for the positive square root of the absolute real
multiplier of \(a\), and \(r_f(g)\) for the inverse square root of the
finite idelic absolute value of the multiplier of \(g\).
`inverseAdelicScaleCharacter` evaluates \(\chi\) on the central scalar
\(r_f(g)/r_\infty(a)\). The product formula gives equal scales on
diagonal rational points.

`adelicActionOfQuotient` pulls an action back from
\(G_1\times G(\mathbb A_f)\) and multiplies it by this character.
Its restriction to the real factor is `extendNormOneAction` with
character \(\chi^{-1}\). On the finite factor it multiplies the
original action by `finiteScaleCharacter`, which is trivial on a
compact subgroup. The action on diagonal rational points agrees
with the action of their images in the quotient.

`finiteScaleTwistedHeckeSum_eq_adelicAction` identifies the weighted
finite sum in quotient coordinates with the ordinary finite coset
sum for the extended action. The proof evaluates the finite action
at each representative and multiplies the two scalar coefficients.
