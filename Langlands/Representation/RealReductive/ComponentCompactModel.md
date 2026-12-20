# The compact Levi action on the identity component model

Let $P$ be a parabolic pair of an inner type group $G$, let $\sigma$ be a
unitary representation of its zero Levi $M$ and let $\nu$ be any exponent.
Write $K$ for the maximal compact and $K_0$ for the maximal compact of the
identity component. `componentCompactModel` is the injective map $E$ from
the normalized induction to $L^2(K_0,V_\sigma)$ obtained by following
`componentInductionEquiv` with inclusion into the ambient function space.

For $m\in K\cap M$, `ae_componentCompactModel_compactLevi` proves that
almost everywhere on $K_0$ the induced action $\pi$ satisfies
\[
   E(\pi(m)x)(k)=\sigma(m)(Ex)(m^{-1}km).
\]
For continuous compact picture vectors this follows from left translation
and covariance under right multiplication by $m^{-1}$. Conjugation by a
compact element preserves probability Haar measure on $K_0$ by uniqueness,
so precomposition gives an isometry on $L^2$. Composing with the bounded
coefficient action and using density proves the formula for every vector.

If $F$ acts pointwise by a bounded operator $B$ in this model, then
`ae_componentCompactModel_conjugate` shows that $\pi(m)F\pi(m)^{-1}$ acts
pointwise by $\sigma(m)B\sigma(m)^{-1}$. Apply the action formula twice,
using preservation of null sets under conjugation. Finally, for $m$ central
in $G$, the compact variable stays fixed. `action_eq_smul_of_compactModel`
therefore recovers a scalar action on a vector from the same scalar action
on almost all of its values.
