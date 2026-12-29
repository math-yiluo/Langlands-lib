# The ordinary Aubert comparison by opposite induction

`ordinaryInduction` proves both assertions of
[`OrdinaryInductionStatement`](OrdinaryInduction.md). The first builds an
ordinary piece for a given Aubert model. The second constructs such a model
with descent for finite-length representations of the whole group.

## Removing the extensions

Write $R$ and $A$ for the operators on the restricted tempered and
co-tempered representations $W$ and $V$. Let $I$ and $J$ denote the two
induction functors in the coefficients, with $J$ the model's induction
functor. Write $E=b^{-1}I(f)a$ for `P.extension` and
$\mu:V\cong J\tau$ for `P.target M.ι`. Using ordinary function composition,
`ordinaryPiece` takes
\[
 T=E^{-1}\circ R,\qquad U=J((f')^{-1})\circ\mu\circ A.
\]
Cancelling inverse pairs gives $E\circ T=R$ and
$\mu^{-1}\circ J(f')\circ U=A$. Since `Regular` assumes $R\ne0$ and
$A\ne0$, the first identity gives $T\ne0$ and $E\ne0$, and the second
gives $U\ne0$.

The equality $b\circ E=I(f)\circ a$ allows
[`dualMap_inducedDualTargetIso`](AubertInductionModels.md) to apply
naturality of $DI\cong JD_L$. Under the chosen identifications, the dual
of $E$ is $J(e)$ with $e=v\circ D_L(f)\circ u^{-1}$. This proves
`dualE` without identifying $e$ with $f'$. The deformation in `Regular`
already compares the transported dual of $T$ with $U$. The coefficients
supply irreducibility and at most countable dimension of $\tau$.
Taking both source and target inclusions on each side to be identities
makes the duality squares commute and the co-tempered source inclusion
surjective, as `AubertModel.Ordinary` requires.

## Descent for the whole group

Bijectivity of $R$ gives an isomorphism of smooth representations, which
lifts to the full subcategory of finite-length objects. Applying $D$ and
conjugating by $\iota:DW\cong V$ gives an automorphism of $V$. Its
underlying linear equivalence supplies `B`, with forward map equal by
definition to `dualMap D ι ι R` on vectors. The model uses the identity
homomorphism of the group for restriction. Its surjectivity and
`SmoothRep.finiteLengthProperty_stableUnderRetracts` give
[`AubertModel.Descent`](SwapAssembly.md). The same coefficients and
regularity hypothesis now give the ordinary piece by the first construction.
