# Signed permutations and lines of functionals

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.10 pp. 29–30, uses permutations of identical
blocks and individual twists. Lemma 6.3.1 on pp. 106–107 uses a twist
normalized by a Whittaker functional. This derived lemma explains the
effect on functionals of composing such operations on many factors.

For each block label $b$ let $V_b$ be a complex vector space and
$L_b\subseteq V_b^*$ a subspace. Let $d:I\to B$ be a finite list of
labels. Suppose that for each occurring label, $L_b$ has dimension one
and every member is fixed by precomposition with $T_b$. In the
Whittaker application $L_b$ is the space of equivariant functionals
on that block. Both the line and the twist depend on the label alone.

Take a functional $\Omega$ on $\bigotimes_{i\in I}V_{d(i)}$. Suppose
each slice, obtained by holding all but one pure tensor entry fixed,
belongs to the line for the remaining entry. Then $\Omega$ is fixed by
`SignedTensor.action` for every permutation preserving labels and
every choice of flips. This calculation needs no involution law on the
twists and also covers the empty product.
