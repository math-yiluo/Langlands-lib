# Transport of Hilbert GL blocks by pullback and scalar twist

In the comparison of inducing data in AGIKMS §1.7, a change on one GL factor can
involve both a substitution in the matrix argument and a scalar character.
`ArchimedeanGLFactor.BlockChange` separates this operation from the particular
standard modules used to identify the parameter. It takes a smooth surjective
endomorphism $\alpha$ of $\mathrm{GL}_n(F)$ carrying the unitary compact
subgroup $K$ into itself, and a smooth character $\chi$ of absolute value one,
trivial on $K$. For $F=\mathbb R$ or $\mathbb C$ all derivatives are real.

`BlockChange.change` gives the representation
$g\mapsto\chi(g)\pi(\alpha(g))$ on the original Hilbert space. Joint
continuity follows by composition and scalar multiplication. The character has
unit norm, so unitarity is preserved. A closed invariant subspace for the new
action is invariant for the original action by surjectivity of $\alpha$ and
nonvanishing of $\chi$. This proves preservation of irreducibility.

The remaining results are derived from the definitions of smooth vectors and
infinitesimal equivalence. A smooth vector stays smooth by the product rule
for smooth maps. Its new compact orbit lies in the old compact orbit, so
compact finiteness persists. Differentiate the orbit along the matrix
exponential at zero. The chain rule for $\alpha$ and the product rule for
$\chi$ give
$$
d\pi'(X)v=d\pi(d\alpha_1 X)v+(d\chi_1 X)v.
$$

Given infinitesimal equivalences for the original and changed Hilbert actions
with function blocks $b$ and $b'$, `BlockChange.exists_map` embeds $b$'s
compact-finite vectors into the Hilbert space via `BlockEmbedding`, regards
them as smooth compact-finite vectors for the changed action and applies the
second equivalence. This gives an injective complex-linear map $m$. For the
compact actions it satisfies $b'(k)m=m b(\alpha(k))$. For the Lie actions it
satisfies the displayed derivative formula with $m$ inserted on the original
vectors. Only forward preservation of $K$ is required, and no surjectivity of
$m$ is asserted.
