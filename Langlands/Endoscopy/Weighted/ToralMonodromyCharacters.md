# Characters of integral cocharacter coinvariants

For monodromy $m:G\to\operatorname{Aut}(D)$, let $Y$ denote the geometric
cocharacter lattice. `ToralMonodromy.Classes m` is the quotient $Y_G$ by
all $gy-y$ for the covariant action `LocalDuality.cocharacterAction m`.
The quotient retains torsion. All constructions here are algebraic and
follow from the universal property of this quotient.

`mem_fixed_iff` compares the two conventions for the action. In the
weighted parameter `originalSystem`, the dual action evaluates the
character at the image of $y$ under the coweight equivalence. The covariant
action applies its inverse. Substituting that inverse in the fixedness
equality, or the forward equivalence in the reverse direction, identifies
the two fixed subgroups pointwise.

`characterEquiv` gives the group isomorphism
$$
\operatorname{Hom}(Y_G,\mathbb C^\times)\simeq \widehat T^{m(G)}.
$$
It pulls back along `project m`. Its inverse is
`LocalDuality.onCoinvariants`. Evaluation on representatives proves both
inverse laws, using surjectivity of `project` for characters on $Y_G$.
`mem_fixed_iff_range` expresses fixedness as inclusion of $m(G)$ in the
stabilizer of the parameter.

For $m(G)\subseteq n(H)$, `push` takes $[y]_G$ to $[y]_H$. Each defining
relation at the source already holds at the target. Representatives prove
surjectivity and transitivity. Under `characterEquiv` the pullback on
characters becomes the inclusion of fixed subgroups (`characterEquiv_push`).
