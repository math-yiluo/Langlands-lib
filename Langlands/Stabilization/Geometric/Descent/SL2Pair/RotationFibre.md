# Support on the rational quarter-turn fibre

Consider the orbital basis label of the quarter turn paired with a shear
in the product over $\mathbb Q$. Assume the Jordan, centralizer and global
model inputs of [the slice](ModelLabels.md), and let $S$ contain the
essential places. Take the fibre $I$ of rational semisimple classes over
the semisimple class of this label, for the trivial central extension.
Write $d_0$ for `quarterTurnFibre`. This is the outer indexing set and a
specified index for Arthur, *A stable trace formula II*, §1, (1.4).

For any $d\in I$ and any rational representative $x$ of $d$,
`quarterTurnFibre_local` compares the localizations of $d$ and $d_0$.
They have the same image in the local class set, so $x$ is conjugate to
$c$ over the tuple of completions at $S$. If its invariant weight is
nonzero, the definition of the indicator supplies an adelic element
conjugating $x$ into the split levels outside $S$. Since the real place
belongs to $S$, [rational conjugacy](RotationRational.md) applies.
Consequently $d=d_0$ (`eq_quarterTurnFibre_of_weight_ne_zero`).

`quarterTurnRep` chooses $c$ itself in its class and the representative
of `RationalSS` elsewhere. It represents the stated class in both cases.
For these representatives $x_d$ the [weight at $c$](Levels.md) equals one.
For every $b:I\to\mathbb C$, `quarterTurnFibre_finsum` therefore gives

$$
\sum_{d\in I} i(x_d)b(d)=b(d_0).
$$

The proof uses the support of the weighted summand. It requires neither
finiteness of $I$ nor any restriction on $b$ away from $d_0$.
