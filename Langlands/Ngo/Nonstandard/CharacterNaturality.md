# Natural change of coefficients for paired characters

[Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §§1.12.4–6, pp. 24–25, uses the compatibility of the character comparison with the Weyl actions, then twists by the common outer torsor. Compare [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Definitions 17.3–4 and Proposition 17.5, pp. 172–173. `Langlands.Ngo.Nonstandard.CharacterNaturalityStatement` isolates the linear algebra that allows a change of coefficients and a change of lattice maps in the same diagram.

## The square

Take two rational isogenies $\psi:A\to B$ and $\chi:C\to D$, writing $X_A,\ldots,X_D$ for their character lattices. For integral linear maps $u:X_A\to X_C$ and $v:X_B\to X_D$, `CompatibleSquare ψ χ u v` is the equality
$$
 u_{\mathbf Q}\psi^*=\chi^* v_{\mathbf Q} : X_{B,\mathbf Q}\to X_{C,\mathbf Q}.
$$
For commutative rings $R,S$ and a unital ring map $\varphi:R\to S$, let $e:R\otimes X_B\simeq R\otimes X_A$ and $e':S\otimes X_D\simeq S\otimes X_C$ be linear over $R$ and $S$ respectively. All unmarked tensors are over $\mathbf Z$. Assume `IdentifiesCharacters` from [CharacterLattices](CharacterLattices.md) for $\psi,e$ and $\chi,e'$. If $m_2=$ `secondIndex ψ` is a unit in $S$, the statement asserts
$$
 (\varphi\otimes u)e(z)=e'((\varphi\otimes v)z)
 \qquad(z\in R\otimes X_B).
$$
The two vertical maps here are `TensorProduct.map` using the underlying integral linear map of $\varphi$. The quantifiers do not require $R$ and $S$ to be in the same universe.

## Origin of the unit condition

For $x\in X_B$, the vector $\psi^*(m_2 x)$ lies in $X_A$, say it equals $y$. The square gives $\chi^*(v(m_2 x))=u(y)$. Agreement on integral pairs gives the asserted formula at $1\otimes m_2 x$, where both sides equal $1\otimes u(y)$. Additivity and cancellation of $m_2$ in the **target** give the formula at $1\otimes x$. Both sides are $\varphi$-semilinear, so these generators suffice. This explains the asymmetric hypothesis. Existence of the two comparisons is a separate statement with unit hypotheses for both indices of each pair.

For one pair and identity coefficient map, take $u,v$ to be the character actions of corresponding Weyl elements or simultaneous pinned automorphisms. The result is equivariance. With identity lattice maps it is compatibility under change of the coefficient ring. This formulation stops before descent of schemes or identification of invariant rings.
