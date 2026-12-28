# Uniqueness of the coefficients of a truncated kernel

In Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3–4, pp. 63–64, the truncated kernel has an expansion in polynomial multiples of finite order characters of the truncation lattice. The constant term of interest is the polynomial at the trivial character evaluated at the origin. `TraceCoefficientStatement` isolates the uniqueness assertion and its use in V.4.

## Ray expansion

Fix an additive abelian group $L$, a direction $d\in L$ and a function $K:L\to\mathbb C$. `HasRayExpansion K d p` means that there is a finite set $S$ of characters and a positive integer $N$ such that

* $\chi(Nx)=1$ for $\chi\in S$ and all $x\in L$, and $p_\chi$ is identically zero off the frequency set, meaning for $\chi\notin S$.
* For each $\chi,x,y$, the values $p_\chi(x+ny)$ for $n\geq 0$ agree with a complex polynomial in $n$.
* For every $x\in L$, as $n\to\infty$,
$$
 K(x+nd)-\sum_{\chi\in S} p_\chi(x+nd)\chi(x+nd)\longrightarrow 0.
$$

Lean uses monoid homomorphisms from `Multiplicative L` to $\mathbb C$. Their values are nonzero since the domain is a group. In the lattice application with a nonzero interior direction, every translated ray eventually lies in a sector bounded away from the walls. The sector estimate of V.3(ii) gives precisely the decay needed here, regardless of the extension of $K$ outside the chamber. For the zero lattice the ray condition requires exact equality. An exponential bound at the origin alone would give no uniqueness.

## Conclusions

Two such expansions of the same $K$ along the same direction have identical coefficient functions, even if the periods differ. In particular suppose the two [truncated kernels](TruncatedKernel.md) for $(f,\widehat{f'})$ and $(\widehat f,f')$ admit such expansions $p,q$ using the same direction and compact sets $U(T)$. Then $p_1(0)=q_1(0)$, where $1$ denotes the trivial character. Existence of an expansion and the orbital formula for this value are separate questions.
