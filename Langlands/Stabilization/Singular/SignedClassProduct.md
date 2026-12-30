# Product formula for the signed class sum

`SignedClassProductStatement` gives the expansion underlying Kottwitz, *Stable trace formula: elliptic singular terms* (1986), equation (9.3.1), p. 393, using the form of the normalization in Conjecture 6.10(a)–(b), especially (6.10.1), p. 384.

Let $F$ be a number field and $G$ affine and locally of finite type over $F$. In `SemisimpleDatum` take connected reductive inner forms $J,G$ with represented derived groups, the derived group of $G$ simply connected, and a section of $J$ with represented connected reductive full centralizer and represented inverse image in the derived group. Consider the adelic conjugacy classes in the geometric class transported from this section. For a class $b$ write $b_v$ for its ordinary class at $v$.

`placePointSign` takes the sign of the neutral centralizer of the corresponding section over the completion. At every $b_v$, any representative gives the value $e_v(b_v)$ defined by `placeClassSign`. These signs equal one off a finite set depending on $b$, and their product over all places, including the infinite ones, equals `classSign` of $b$.

Now fix a reference adelic class $a$, a finite set $S$ of places, complex functions $\Delta_v,O_v$ on the ordinary local classes, a family of characters $\omega_b$ of `r.parameters`, and a parameter $\kappa$. For each $b$, assume the factors $\Delta_v(b_v)$ are one almost everywhere and have product $\omega_b(\kappa)$. Each $O_v$ has finite support contained in the classes satisfying `MatchesAt`. Outside $S$, it is one at $a_v$ and zero elsewhere. Put
$$
P(b)=\prod_v O_v(b_v),\qquad U_v=\sum_c\Delta_v(c)e_v(c)O_v(c).
$$
Then $P$ has finite support, $U_v$ equals one almost everywhere, and
$$
\sum_b\omega_b(\kappa)e(b)P(b)=\prod_v U_v.
$$
The left side is `kappaOrbitalSum`. The finite support identity is accompanied by the sum and product limits. This formulation leaves the characters arbitrary subject to the stated normalization. Applications to (9.3.1) must supply the obstruction characters and identify the orbital coefficients with the appropriate integrals and local transfer factors.
