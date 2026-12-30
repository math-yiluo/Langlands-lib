# Stable conjugacy and quasi-split fixed groups

`StableFixedIsoStatement` isolates the inner-form argument of Waldspurger,
*L’endoscopie tordue n’est pas si tordue*, §5.3(iv), p. 60.

Let $K/F$ be a finite Galois extension of fields. Let $H$ be a group
scheme over $F$ with automorphisms $\alpha,\beta$. Suppose $i:D\to H$
and $j:E\to H$ present the neutral fixed groups of $\alpha$ and $\beta$,
respectively, as connected open subgroups of the representing fixed groups.
Assume $D$ and $E$ are quasi-split connected reductive groups over $F$.
Suppose $x\in H(K)$ satisfies

$$
\operatorname{Int}(x)\circ\alpha_K=\beta_K\circ\operatorname{Int}(x),
\qquad x^{-1}\sigma(x)\in i(D(K))\quad(\sigma\in\operatorname{Gal}(K/F)).
$$

Then there exists an isomorphism $D\simeq E$ over $F$.
The assertion does not specify its restriction to $K$.

In the application the two actions come from conjugation by stably
conjugate elements, with $x$ taking the first to the second. The restriction
of $\operatorname{Int}(x)$ to $D_K$ identifies it with $E_K$. Its Galois
translates differ from it by precomposition with inner automorphisms of
$D_K$, by the condition on $x^{-1}\sigma(x)$. This is the inner twist in
the manuscript. Uniqueness of the quasi-split inner form gives the claimed
isomorphism. The argument uses neither torsion nor a valuation once the
fixed groups and transporter have these properties.
