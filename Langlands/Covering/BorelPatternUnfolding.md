# Unfolding a single Weyl term

Let `K` be a number field and let `v` be a permutation. Write `N` for the
upper unitriangular group over the adeles and `H` and `V` for its plus and
minus patterns for `v`. Multiplication is the Weyl factorization from
`H × V` to `N`. The plus and full pattern boxes are fundamental domains
for translation by their respective rational points.

The theorem `borelWeylUnfolding` starts from a measurable complex-valued
function on `N` that is left invariant under `H`. It assumes that the
integral on the full box of the sum of norms of its translates by
`V(K)` is finite. Under this absolute-integrability bound, the left
periodization over `V(K)` integrates to the integral of the function
on `V`, and the latter is integrable. The measures on the three groups
are the entry products of a scalar additive Haar measure of covolume one.

The rational minus representatives unfold the box integral to one over a
fundamental domain for the rational plus group in `N`. The domain
`borelWeylDomain` given by the plus box times the entire minus group
is another such domain. Invariance under the rational plus group gives
identical integrals over these domains. Using the product measure of the
Weyl factorization, left invariance under the adelic plus group removes
the dependence on the plus factor, and its box has measure one.

This is the single-cell change of domain in Kazhdan–Patterson,
*Metaplectic forms*, Proposition II.1.2, printed p. 110, PDF p. 77.
Literature ID `kazhdan-patterson-1984-metaplectic-forms`, SHA-256
`0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
The sum of norms bound is the one used in Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series*, II.1.6–7, printed
pp. 87–88 and 91–93, PDF pp. 10–11 and 14–16 of
`06.1_pp_78_100_Definitions.pdf`. Literature ID
`moeglin-waldspurger-1995-eisenstein-definitions`, SHA-256
`948dbfd356c2f068c1dc793a52e4c700334eb5236b740f1c775da535b747111c`.
