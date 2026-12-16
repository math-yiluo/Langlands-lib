# Toral functions and Weyl invariants for a nonstandard pair

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.12.4–6, pp. 24–25, constructs an isomorphism of Cartan spaces from the character lattices and passes to the Weyl quotients. [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Proposition 17.5 and the paragraph following it, p. 173, also identifies the discriminant divisors. This module states the split ring comparisons in `Langlands.Ngo.Nonstandard`.

## Character pullback on functions

For `ψ : Isogeny A B`, let $f=\psi^*:X_{B,\mathbf Q}\to X_{A,\mathbf Q}$ be rational character pullback. Use the [two indices](CharacterLattices.md) $m_1,m_2$ of the intersection in $X_A,fX_B$, respectively. Over a commutative ring $R$ write
$$
 P_A=\operatorname{Sym}_R(R\otimes_{\mathbf Z} X_A),\qquad C_A=P_A^{W_A}
$$
and likewise for $B$. These are `toralAlgebra` and `toralInvariants` from [ToralQuotient](../ToralQuotient.md). Write $\ell_A(y)$ for the image of $1\otimes y$ in $P_A$.

`IdentifiesLinear ψ t` means that an $R$-algebra isomorphism $t:P_B\to P_A$ sends $\ell_B(x)$ to $\ell_A(y)$ whenever $f(x)=y$ for integral characters $x,y$. For an $R$-algebra isomorphism $c:C_B\to C_A$, `RestrictsToInvariants A B t c` means that $c(g)=t(g)$ in $P_A$ for every $g\in C_B$.

`ToralComparisonStatement ψ R` assumes that both indices are units in $R$. It asserts existence and uniqueness of $t$ satisfying `IdentifiesLinear`. For every such $t$ it further asserts

* $\operatorname{Sym}(u_R)t=t\operatorname{Sym}(v_R)$ for every pair of integral endomorphisms $u,v$ of $X_A,X_B$ satisfying $u_{\mathbf Q}f=fv_{\mathbf Q}$,
* existence and uniqueness of $c$ satisfying `RestrictsToInvariants`.

The character comparison induces $t$ by the symmetric algebra construction. For uniqueness one tests on $m_2 x$, which maps into $X_A$, and cancels $m_2$ in $R$. The same test explains the [commuting square](CharacterNaturality.md) assertion. The [Weyl comparison](WeylComparison.md) gives such squares for corresponding Weyl elements in both directions, so the restriction to invariants has an inverse.

## Root products

Let $\Delta_A=\prod_i\ell_A(\alpha_{A,i})$ and likewise for $B$, including both signs of every root. `ToralDiscriminantStatement ψ R` assumes also that $2$ is a unit in $R$. For any $t,c$ satisfying the two predicates it asserts
$$
 c(\Delta_B)=s\Delta_A\qquad\text{for some }s\in R^\times .
$$
The root scale bounds in `RootScalingStatement` explain the extra assumption. If a matched root maps to $a/b$ times another in lowest positive terms, then $b\mid 2m_2$ and $a\mid 2m_1$. Apply `IdentifiesLinear` to the integral pair obtained by clearing $b$. Both integers are units in $R$, so multiplying these comparisons gives the asserted unit factor without mapping $\mathbf Q$ into $R$. This statement concerns the equations themselves and makes no reducedness assertion over a general ring.
