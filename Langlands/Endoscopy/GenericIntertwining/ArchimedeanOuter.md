# The reflection operator on smooth sections

In the determinant-minus-one case of AGIKMS, arXiv:2410.13504v3, §1.7,
the representative is the connected Tits representative of
$w_T\epsilon^{-1}$ multiplied **on the right** by $\epsilon$. Appendix A.6
uses $L(\widetilde w)$ after a same-Levi integral. In inverted coordinates
$L(\epsilon)$ acts by $F(g)\mapsto F(g\epsilon)$, so the rightmost reflection
in the representative acts first on the section. The module gives this
operator and the underlying transport on the special orthogonal group.

`Component.Outer P Q` specifies how $\tau=\operatorname{Ad}(\epsilon)$
transports the parabolic pair $Q$ to $P$ on $H$. The hypotheses give an
exponential-compatible linear equivalence on the Lie algebra, preservation
of the maximal compact subgroup, the zero Levi and split identifications,
matching radicals and matching $\rho$ forms. These hypotheses concern the
realization of the groups and pairs. `symm` uses $\tau^2=1$ to reverse them.
The target data `act` and `parameter` are pullbacks. In particular the
split parameter $\nu$ becomes $X\mapsto\nu(e.\mathrm{split}(X))$. This
preserves and reflects vanishing of the real part by surjectivity.

For a continuous complex linear map $A$, `smooth_pull` computes each
iterated right derivative of $A\circ f\circ\tau$ by applying the Lie map
to the word, evaluating at $\tau h$ and applying $A$. It uses the chain
rule along each transported one-parameter subgroup, then uniqueness of the
derivatives. `family_pull` gives joint continuity for families. When $A$
intertwines the zero Levi representations, `pull` maps normalized sections
to normalized sections. The proof moves all three factors through $\tau$
and uses the two exponent identities. `reflection` specializes this to
the graph criterion of `ArchimedeanRestriction` when the pair and exponent
are fixed and $A$ is involutive.

`translateByτ` takes $A$ to be the identity into the pulled-back inducing
representation. For `left` the two charts are exchanged by right
multiplication by $\epsilon$ and the argument in each chart is transformed
by $\tau$. This proves membership in the new section space, with the same
optional reflection equation, and gives `res_left` for both entries.
Left translations commute with this operation by associativity, so `left`
is an intertwiner for the full group. The construction does not require
$\epsilon$ to centralize the split subgroup or to lie in $H$.
