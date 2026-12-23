# Lie algebra transfer in descent at a semisimple point

`Langlands.Endoscopy.Transfer.Centralizer.CentralizerTransferStatement` is a conditional reduction for a nonarchimedean local field of characteristic zero. The model is Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, manuscript of 15 May 2006, §3.11, pp. 41–43 (`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256 `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`). In the notation of formula (1) on p. 42 and the calculation on p. 43 the expansion is

\[
 O_{\gamma_1}^{\widetilde G,\omega}(f)
 =\sum_y c[y]\sum_{j\in J[y]}\phi_{Z,j}(X_{Z[y]})
    O_{\bar Y}^{\bar G[y]_{\rm SC}}(\phi_j).
\]

The ordinary transfer of $\phi_j$ to $\bar{\mathfrak h}$ is split into tensors on $\bar{\mathfrak h}_{\rm SC}$ and $\mathfrak z_{\bar H}$. The next transfer goes **from the second group to the first** in the nonstandard triple $(H_{\epsilon,{\rm SC}},\bar H_{\rm SC},j_*)$. The two central test factors remain in the expression.

## Normalization and hypotheses

The three named premises belong to [Transfer.Matching](Matching.md) (`MatchingStatement`), [LieTrace.OrdinaryImplication](../LieTrace/OrdinaryImplication.md) (`OrdinaryImplicationStatement`) and [LieTrace.NonstandardImplication](../LieTrace/NonstandardImplication.md) (`NonstandardImplicationStatement`). No fundamental lemma is invoked here. `Ordinary` supplies endoscopic geometry, compatible measures and ordinary kernel comparison. `Pair` supplies a Levi triple, compatible measures and nonstandard kernel comparison. Both supply transversals at every index, with regularity and, for the nonstandard pair, rational points on both sides. The Lie orbital integrals are the normalized $J$ of `LieKernel.Kernel`, with the non-discriminant factor in

\[
 M_i(h)=\sum_{x\mapsto y_i}\Delta(y_i,x)J_x(h).
\]

The three stable sums `Ordinary.stable`, `Pair.second` and `Pair.first` use $J$ without a factor. `Branch.split` requires that every ordinary target stable sum lie in the finite complex span of $b(W_i)\,\mathrm{Pair.second}_i(k)$. The first conclusion replaces the ordinary stable sum by $M(h)$ and `second` by `first` in this span inclusion.

For [descent parameters](SemisimpleDescent.md) $C$ and a set $U$ of rows near $t$, `Expands` requires that the normalized group row `A.rows.row` on $U$ be a finite linear combination of $a(Z_i)M_i(h)$ from branches satisfying `Lifts`. Here $a,b$ are Schwartz–Bruhat tests on the two coordinate spaces. `Lifts` realizes $a(Z_i)b(W_i)\,\mathrm{Pair.first}_i(k)$ by one normalized auxiliary stable orbital integral on a possibly smaller neighborhood for every triple of tests. Thus all class identifications, component indices, measure and factor comparisons, and the conversion of the displayed source formula to normalized rows are required of the geometric application. The coordinates are arbitrary maps and the structure does not construct centralizers or assert the existence of such expansions or lifts. The empty sum covers vanishing rows.

The second conclusion gives one auxiliary test realizing the normalized group row near $t$. If the target parameter space is zero dimensional and the expansion is available near every parameter for each source test, the last conclusion gives `Matches A.A f g` on all required rows for a single auxiliary test $g$ per $f$. This uses the full stabilizer and the raw factor as in [Matching](Matching.md).
