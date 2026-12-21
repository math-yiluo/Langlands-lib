# Right self-adjunction for the rational terminal functor

For the rational points of a connected reductive group over a nonarchimedean local field, fix a maximal split torus, generic cocharacter and ordering of the simple roots. Write $F_t$ for `rationalAubertRankFunctor`, the terminal quotient in removed-root degree $r-t$ using natural number subtraction. It is defined on all smooth representations. The composite $H_t(A)=(F_t A)^\vee$ satisfies

$$H_t^{\mathrm{rightOp}}\dashv H_t.$$

This is `rationalAubertRankAdjunction`. In particular there is a natural correspondence between maps $B\to H_t A$ and $A\to H_t B$.

For each standard parabolic, `standardIntegralDuality` obtains its compact coset space from dynamic parabolic compactness and uses the standard projection's continuity. Reductive unimodularity and reductivity of the dynamic centralizer give the parabolic modulus formula. The compact quotient construction then gives natural induction duality realized by integration over the whole group. Applying `Complex.terminalAdjunction` to the complementary root subsets proves the assertion.

The construction is derived from the normalized terminal model of AGIKMS, Appendix B, §§B.1–2, pp. 157–159, to study the induction comparison of Theorem B.2.3(5). The functor $F_t$ agrees with the connected Aubert functor on the support-size-$t$ subcategory by `rationalAubertRankIso`.
