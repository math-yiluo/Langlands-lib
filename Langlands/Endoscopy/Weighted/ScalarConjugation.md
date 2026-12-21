# Galois invariance of upper Arthur weights

Let $K/F$ be an extension of nonarchimedean local fields. Write $e_G$ for
transport of points along the ambient isomorphism of a `LeviExtension` $E$.
The subgroup `E.upperIntegralPoints B'` of $G_K(K)$ is the inverse image
under $e_G$ of the integral points of the upper model $B'$.

Suppose $\sigma$ is an $F$-automorphism of $K$ preserving the normalized
order on $K$ and sending this subgroup into itself. For two matching
parabolic charts, `Matches.height_conjugate` gives
$$
H_{P'}(e_G(\sigma g))(E\chi)=H_{P'}(e_G(g))(E\chi)
$$
for every $g\in G_K(K)$ and every rational character $\chi$ of the lower
Levi. Here $E\chi$ denotes the extension transported to the upper Levi.

Indeed, decompose $e_G(g)$ by the upper chart. Equality of parabolic
images on $\operatorname{Spec} K$ realizes its parabolic factor as the
transport of a point $y$ of $P_K$. The remaining factor lies in the upper
integral subgroup in these coordinates. Naturality of coefficient
conjugation for the inclusion $P\to G$ gives the same decomposition for
$\sigma g$ with $\sigma y$ and a still integral remainder. For either
factor, `Matches.factors` and `retract_character` identify the character
used in the height with the scalar extension of the character of $P$
obtained by retraction to the Levi. Evaluation of an extended character on
$\sigma y$ is the conjugate of its evaluation on $y$. Taking orders gives
`valuationHeight_conjugate` and hence the displayed equality.

For two local Lie families with a common fixed flat and a `TorusAlignment`,
`TorusAlignment.weight_conjugate` gives equality of the upper Arthur weights
at $e_G(\sigma g)$ and $e_G(g)$ for every upper orbit label. The chart
bijection gives a matching lower chart for each upper chart. The two
negative upper heights, restricted to the extended characters, define the
same functional on the lower character group. Applying `lift_eq` to both
identifies their lifts to the flat. Thus all the vertices agree individually,
so the projected hull and its volume agree.
