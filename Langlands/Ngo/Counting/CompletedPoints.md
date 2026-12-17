# Periodic and rational points over the completed maximal unramified field

`Langlands.Ngo.Counting.CompletedPointsStatement` supplies the comparison on geometric group points for Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145. It applies to affine groups of finite type over any nonarchimedean local field $F$.

Write $K$ for its separable closure, $I$ for inertia, $U=K^I$ and $L$ for the metric completion of $U$. There are lifts of geometric Frobenius through the absolute residue homomorphism. Each such lift satisfies `IsFrobeniusLift`. For the canonical embedding $j:U\to L$ and a group $G$ as above, the lift acts on $A=G(K)^I$ by an automorphism $\rho$ and induces an automorphism $s$ on $G(L)$ by extension to the completed field.

There is an injective homomorphism $J:A\to G(L)$ with $J\rho=sJ$. Each $a$ and $J(a)$ comes from a common $U$-point by change of coefficients. The image of $J$ consists exactly of the points having a positive period under $s$. Restriction gives a group isomorphism from $G(K)^{\operatorname{Gal}(K/F)}$ onto the fixed subgroup of $s$, compatible with the two extensions of coefficients on $G(F)$. This is a group comparison. Topological and integral model comparisons require further results.
