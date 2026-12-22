# Orthogonality on the norm-one quotient

Let $F$ be a number field with compact additive adele quotient, and let $R,S$ be cuspidal operator realizations for $\mathrm{GL}_{r+1}$ over $F$. Assume that the split centre acts trivially on both. The theorem `normOneRationalPairing_eq_zero` gives

$$
\int_{\mathrm{GL}_{r+1}(F)\backslash\mathrm{GL}_{r+1}(\mathbb A_F)^1}
   \overline{x(g)}\, y(g)\,dg=0
$$

for every $x\in R$, $y\in S$ when the two operator isomorphism classes are different. Here the measure and continuous representatives are those of `normOneRationalPairing`. This supplies the single-block vanishing needed when pairing cuspidal data along a Levi.

## From a Hilbert pairing to a bilinear pairing

For linear maps $u,v$ from the two spaces to a common complex inner product space, `mixedClassPairing` sends $(\bar x,y)$ to $\langle u(x),v(y)\rangle$. Its first variable belongs to the conjugate realization of $R$. Composing the inverse of the antilinear `conjugateEquiv` with the conjugate-linear first argument makes this pairing bilinear. This construction uses arbitrary maps and does not require descent.

`class_contragredient` assumes invariance under simultaneous finite adelic and archimedean compact actions and the infinitesimal skew identity for real Lie algebra elements. Conjugation commutes with these actions by `CuspidalConjugateRealization`. A nonzero value therefore makes $S$ contragredient to the conjugate of $R$ by `CuspidalOperatorRealization.isContragredientOf_of_nonzero_invariant`.

## The class maps

Triviality on the split centre supplies descent for `RealizationSummand.classMap` into the common cuspidal $L^2$ space. Right translations are isometries. Equivariance gives the two group invariances, and `generalLinearCuspidalFormClassDerivative` computes the derivatives of both translated vectors along the same exponential curve. Differentiating their constant inner product gives the Lie algebra identity. This proves `classMap_contragredient` for nonzero pairings.

`classMap_inner` passes through `canonicalL2Equiv` and applies `inner_eq_normOneRationalPairing` to the canonical classes. If the integral were nonzero, the image of $x$ would have nonzero self-pairing as well. Applying the criterion to the self-pairing and the mixed pairing makes $R$ and $S$ contragredient to the same realization. `IsContragredientOf.nonempty_equivalence` would then identify their classes, a contradiction.
