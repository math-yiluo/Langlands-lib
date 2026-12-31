# Getting the intertwining law from split inclusions

`sectionUp` and `sectionDown` transport intertwiners between an imaginary
twist and an inducing representation at zero. They use `sectionMap` with
the given compact picture equivalence on the twisted side and the identity
on the other side. The parameter zero gives the original representation
because its height character is trivial.

`SplitWeightNaturality` asks for agreement on the compact subgroup after
applying weights when the intertwiner is an inclusion with an equivariant
left inverse and the target is at zero. The following graph argument shows
why that restricted assertion suffices.

Let $f$ intertwine $\sigma_t$ with $\tau_s$. Form
$\rho=\tau_s\oplus\sigma_t$ using `TemperedOmega.directSum` on the imaginary
twists. The weighted family provides a weight $U$ for $\rho$. Both coordinate
inclusions split, as does the graph inclusion $z\mapsto(fz,z)$ with left
inverse the second projection. Suppose $w(k)=f(v(k))$ on the compact subgroup.
Lift $w$ and $v$ to the two axes by `sectionUp`, giving sections $x,y$.
Their sum has compact values $(f(v(k)),v(k))$.

Apply the split law to $x$, $y$, and $x+y$. Since
$U(0)(x+y)=U(0)x+U(0)y$, projecting the graph identity to the first
coordinate gives exactly the desired weight identity at $s,t$. This proves
`weightNaturality_of_split` for every intertwiner without requiring that it
preserve an invariant form or the twisting operators.
