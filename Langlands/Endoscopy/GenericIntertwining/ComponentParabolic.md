# Normalized induction across two components

AGIKMS (arXiv:2410.13504v3), Lemma 2.1.3(b), p. 35, passes from a conjugate
pair on the Levi to induction from a single summand on the connected Levi.
`Component.Reflection.parabolicEquiv` realizes this step for nonarchimedean
smooth induction. Let $H$ be the open subgroup of index two and $P=MN$ a
parabolic with $N\subseteq H$ and continuous Levi projection. Suppose the
chosen involution $\epsilon$ outside $H$ lies in $M$. Write $Q=P\cap H$.
Assume $\pi$ on $M$ splits as the sum of the images of a smooth representation
$\sigma$ of $M\cap H$ under $j$ and $\pi(\epsilon)j$. This is the
`Tempered.ConjugatePieces` condition. The results apply to any such summand.

The projection maps $Q$ into $M\cap H$ since $m^{-1}p\in N$ for the
projection $m$ of $p$. `coefficient` inflates $\sigma$ through that map and
twists by the restriction of the ambient positive half-modulus. Positivity and
$\epsilon^2=1$ force the twist at $\epsilon$ to equal one. Thus `inflate_pieces`
uses the same two linear maps as on the Levi. Smoothness follows by continuity
of the projection and openness of the character kernel. `parabolicEquiv`
applies `flatten` from `ComponentInduction` to obtain
$$
\operatorname{Ind}_Q^G(\delta_P^{1/2}\otimes\sigma)\simeq I_P(\pi).
$$
Here the induction on the left is raw smooth induction with inflation understood.

`connected` induces the same coefficient from $Q$ to $H$.
By induction in stages and `through_pieces`, `parabolic_pieces` obtains a
conjugate pair on $H$ inside the full model. For $U\subseteq H$ and a character
preserved by $\epsilon$, `parabolic_finrank` applies the functional space
decomposition in `ComponentWhittaker` to show that the full Whittaker dimension
is twice that of `connected`, assuming the latter space finite dimensional.
The identification of this latter dimension with the multiplicity on $\sigma$
uses connected heredity and is separate from the induction argument.
