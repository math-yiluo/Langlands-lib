# Proof of the p-adic scalar calculation on induced sections

`padicLeftCocycle` proves [the conditional left cocycle](PadicLeftCocycle.md)
by deriving the compatibility required by `LeftCocycleFromFactorsStatement`
from the supplied field, representation and root data. This is the
calculation in AGIKMS, arXiv:2410.13504v3, Appendix A.6, Lemma A.6.1,
pp. 151–156 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

## The two determinant contributions

`RootData.laws` uses `lambdaPowers` for the extension to $L$ and, in
the unitary case, for the extension to $K$. The square for $L$ is the
permutation determinant at $w$, and both fourth powers are one. The
induced quadratic character has determinant of square one at $w$ by
`determinant_sq_of_neg_one`. This does not require $w^2=1$ in the Weil
group. Thus for the unitary root the two copies of the induced quadratic
character contribute product one, and `RankOne.square` gives
\[
  \bigl(\lambda(K/E)^2\lambda(L/E)^{-1}\bigr)^2
  =\lambda(L/E)^2=\det(P_L)(w),
\]
where $P_L$ is induced from the trivial line over $L$. The special
linear case uses the same square formula for $\lambda(L/E)$ directly.
`RootData.pinned_eq` identifies the pinned classes in these calculations
with those prescribed for the column sums of `Action`.

In `LeviDeterminantProof`, `HasWeights.det` computes the determinant
in the given triangular basis and reindexes the diagonal product by the
exact coroot fibre. The product is $t(\sum\alpha)$ since $t$ is a
character. `LeviPart.split` evaluates the determinant character on
representation classes and applies `leviDeterminant`. Multiplicativity
and invariance under conjugation give
\[
  \det(A_\beta(w))=t\Bigl(\sum_{r(\alpha)=\beta}\alpha\Bigr)\det(P_\beta(w)),
\]
where $P_\beta$ is the pinned action and $r$ denotes restriction.

## From compatible factors to the section identity

`Action.comparison` takes $t\circ j$ as the central character and
`weilDetAt` as evaluation on Weil classes. `Action.compatible` applies
`weilDeligneProduct` at $s=1/2$, where $1-s=s$, to each pair of
opposite weights. The determinant split just proved identifies the
first factor on the fibre with $t(j(x_\beta))$. Replacing the pinned
classes by their row sums, interchanging the two finite sums and using
the column identities proves the required class decomposition. Equality
of opposite field data gives equality of their factors.

`padicLeftCocycle_of_factors` passes this comparison, the lift
discrepancy, its square and the given scalar action to the section
calculation. `padicLeftCocycle` supplies
[`leftCocycleFromFactors`](LeftCocycleFromFactorsProof.md) to this
reduction. In its scalar identity, the pinned determinant from the
paired epsilon factors cancels the product of the paired root factors.
The remaining torus factors multiply to $t(j(x))$ because the exact
fibres partition the coroots. Thus for $\kappa=\lambda^{-1}\epsilon$,
\[
   \kappa_1\kappa_2=\kappa_{21}\,t(j(x)).
\]
With $\tilde c=\tilde b\tilde a z$ in `LiftProduct`, the direct
translation inserts $z^{-1}$ on the left of the section argument.
Its square is one, so the positive half modulus is trivial there.
The assumed action of $\pi(z^{-1})$ contributes precisely $t(j(x))$.
This gives `LeftCocycle` with the second translation acting on
`a.act π` and `q.cast π` identifying the target representations.
