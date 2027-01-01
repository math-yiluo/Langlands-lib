# Refinement of a chamber along a standard face

Let $B$ be minimal with $P^{\mathrm{op}}$ a standard face of $B$. Negating
roots and regular elements gives the reversed face relation. The nilradical
sum for this face (`StandardFace.nilradical_sup_zeroLevi`) shows that
$S=B^{\mathrm{op}}$ minimally refines $P$. Define `ChamberComponent.innerPair`
to be the resulting `zeroLeviRefinement` $Q$ on $M=P.\mathrm{zeroLeviSubgroup}$.
It has split part $\mathfrak a_B\cap\ker\operatorname{proj}_{\mathfrak a_P}$.
Negation commutes with the projection, so its opposite is the minimal pair
in $M$ obtained directly from $B$. Applying the sum formula in the original
orientation gives

$$\mathfrak n_B=\mathfrak n_{P^{\mathrm{op}}}+\mathfrak n_{Q^{\mathrm{op}}}.$$

`inner_radical_le` carries the second summand's subgroup into $N_B$ by
checking the exponential generators.

A compact element of $M$ preserving the inner opposite chamber preserves
both summands, since it belongs to the outer Levi and stabilizes the inner
opposite parabolic. It also preserves $\mathfrak a_B$ by the decomposition
`splitPart_sup_zeroLeviRefinement`. Applying the latter assertion to its
inverse shows that it preserves the centralizer of $\mathfrak a_B$. These
inclusions for the element and its inverse prove that it normalizes the
ambient parabolic subalgebra. Applying `ChamberComponent.exists_rep` inside
$M$ now gives a compact ambient chamber stabilizer in every component of $M$.

There are only finitely many left cosets of `flagSubgroup B`, since this
subgroup contains $G^\circ$. For a coset choose any compact chamber
representative $z$ by `class_representative`. If $m\in M$ lies in that coset,
choose a compact chamber representative $w$ in its $M$-component. The
continuous inclusion sends $M^\circ$ into $G^\circ$, so $w$ also represents
the coset of $z$. By `unique_mod_zeroLevi` the difference $z^{-1}w$ lies
in the zero Levi of $B$. This proves `compare_representatives`.
