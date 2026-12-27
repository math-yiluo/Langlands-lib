# Cap morphisms between successive columns

The diagonal maps of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.7, lower the perverse index by one. For the intermediate extension argument of Proposition 7.7.4, the unshifted columns can be grouped into one object. This module proves the additive category facts needed to use the same endomorphism under different stalk evaluations.

An `IsColumnSum` decomposition of $R$ consists of retracts $K_n$ indexed by the integers. Write $i_n$ and $p_n$ for the inclusions and projections. Distinct columns are orthogonal, the inclusions vanish off a finite set $S$, and $\sum_{n\in S} i_n p_n=1_R$. The individual splitting identities are part of the retracts.

For maps $f_n:K_n\to K_{n-1}$, `IsColumnSum.exists_end` constructs
$$
u=\sum_{n\in S} i_{n-1} f_n p_n.
$$
Orthogonality gives $u i_n=i_{n-1} f_n$ on every column, including the zero columns outside $S$.

For an additive functor $G$ to vector spaces and identifications $a_n:G(K_n)\simeq M_n$, `assemble` maps $\bigoplus_n M_n$ to $G(R)$ by the inclusions and $a_n^{-1}$. The projections recover every component, giving injectivity. Evaluating the identity decomposition gives surjectivity. `coordinates` is the inverse, with explicit projection and inclusion formulas. `coordinates_end` uses direct sum induction to identify $G(u)$ with any linear operator having the required values on the individual columns. This lets two evaluations use different coordinates and the same $u$.
