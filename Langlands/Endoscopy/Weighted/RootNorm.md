# Norms of fixed units and the residue action

For the unramified character choice of Mœglin–Waldspurger I.6.3,
p. 164, the [diagram character construction](DiagramChi.md) needs a
criterion ensuring that the quadratic character is trivial on the units
of the fixed field. We use the description by norms as in
Kottwitz–Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, §3.4, p. 7.

`RootCharacter.signSubgroup` consists of the identity and an involution
$\sigma$. For a nonidentity involution of a finite field, the product
$y\sigma(y)$ maps onto the fixed field. Indeed `finite_norm` identifies
the Galois group over the fixed field with the sign subgroup, writes
the field norm as the product over these two automorphisms, and uses
finite field norm surjectivity.

Let $L/F$ be algebraic over a complete nontrivially normed ultrametric
field, with the spectral norm on $L$ and finite residue field. Suppose
$\sigma$ is an involution over $F$ outside the kernel of the residue
action. For an integral fixed element $x$, `approximate_norm` lifts a
solution of the residue norm equation to $y$ with
$\lVert y\sigma(y)-x\rVert<1$. If $x$ is a unit, $y$ is nonzero and
$y\sigma(y)/x$ is a principal unit. Thus any tame character inverted
by $\sigma$ is trivial at $x$, as proved by `fixed_unit`.

In odd residue characteristic `fixed_unit_norm` applies the
[tame extension theorem](TameChi.md) to a supplied continuous
character of the fixed multiplicative group with kernel the image
of the norm. The previous calculation makes every fixed unit lie in
that kernel, hence in the norm image.
