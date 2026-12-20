# The selected induction in the refined diagram

`SelectedApplicationStatement` gives the image-side hypotheses of
`SelectedStandardStatement` in AGIKMS, *Local intertwining relations and
co-tempered A-packets*, §6.4, pp. 111–113, especially Lemma 6.4.3(1). It is a
reduction using a Jacquet filtration and a test section for the convergent
integral in the paper. It neither identifies the normalized reflection nor
uses its action on the selected summand.

Write $A$ for the selected standard of `D`, $P_2$ and $P_1$ for the two
induced representations in `M` and `C`, $i$ for `M.into`, and $\pi$ for the
chosen irreducible. In particular `M.smoothTop` is the smooth representation
on the actual sections of $P_2$. The carrier universe is `max g r` with $G$
in universe `g`, so quotients of $A$ are among the test objects quantified
over by `D.head`. The open-subgroup basis in `StarData.nonarchimedean` follows
from van Dantzig's theorem for the locally compact totally disconnected
Hausdorff ambient group.

## Hypotheses

* `M.JacquetData Q B` uses the parabolic subgroup of $A$ with a
  decomposition $Q$ and the opposite decomposition with the same Levi and
  closed radical $B$. More precisely, it requires a semidirect decomposition
  with this Levi and radical, and second adjointness between normalized
  induction from $Q$ and its normalized Jacquet functor $J$ on the other side.
  There is an irreducible smooth
  representation $T$ of the Levi whose normalized induction is equivalent to
  $A$. The module $J(P_2)$ has `SeparatedJacquetPieces` relative to $T$.
* This filtration condition singles out one graded piece, equivalent either
  to $T$ or to $T\oplus U$ for an irreducible $U$ inequivalent to $T$. Every
  other graded piece has a finite composition series. For each of its factors
  there is a group element acting by scalars of different absolute values on
  that factor and $T$. This is one sufficient form of the Jacquet calculation
  used to detect the Langlands quotient. The two-term alternative allows the
  common general linear part with different tempered constituents at odd
  Arthur length. Establishing the filtration and exponent separation for
  particular inducing data is a hypothesis here.
* `M.Reordering C Q B` uses a refinement
  $F$ of the outer parabolic $Q$ in the sense of `OuterParabolic` and
  `Refinement`, with closed fine Levi. The lift goes from $F$ to another
  parabolic decomposition $E$. `ReorderingFlags` supplies the matrix data
  described below. The two induced spaces are identified by
  representation equivalences with the source and target models of the lift.
  In the coarse Levi a smooth representation inducing to $A$ is a split
  summand of the inner induction. Under the chosen equivalences and
  `Refinement.expand`, $i$ is the outer normalized induction of this inclusion.
  The expansion identity is required for any proof of second countability,
  which follows from the matrix realization.
  In these models `C.reorder` is a nonzero scalar times the operator
  satisfying `Lift.Realizes` for a locally finite Borel measure positive on
  nonempty opens, as in `SelectedNonvanishingStatement`.
* The modules $P_2$ and $P_1$ have matching Jordan–Hölder factors, witnessed by finite composition
  series and an equivalence matching their factors.

## Orders in the matrix realization

`ReorderingFlags` uses a closed embedding $\rho$ of $G$ into a general
linear group over a $p$-adic field. The parabolic $Q.P$ and $B$ are the
preimages of the block parabolic and opposite radical for nondecreasing
integer labels $q$. The image of $\rho$ is factor closed for this pair in
the sense of `CellCriteria.FactorClosed`. For the corresponding matrix
models, `SelfDualBlocks.IsFormGroup.factorClosed_cell` and
`QuasiSplitUnitary.fixedCellFactors` give sufficient criteria for this
condition. The source radical and target
radical conjugated back by the lift are the preimages of the upper
unitriangular block groups for orders $s$ and $t$ respectively.

Write $b_i$ for the real exponent of a coordinate and $a_i$ for its tie
order, corresponding to $V_+,W_0,V_-$ in §6.4. The coarse order satisfies
$q_i\le q_j\Rightarrow b_j\le b_i$. For $s$ a strictly larger exponent
comes first, as does a smaller tie label at equal exponent. For $t$ the
inequality $t_i<t_j$ implies $a_i<a_j$ or $b_j<b_i$. These consequences
of $\prec_2$ and $\prec_1$ allow the coarse parabolic to merge the
zero-exponent blocks.

## Conclusion

`M.SelectedImageInputs C` says that the kernel of a quotient $A\twoheadrightarrow
\pi$ contains every proper subrepresentation, the reordering is nonzero on
$i(A)$, $\pi$ occurs once in $A$, and $i(A)$ has a complement in $P_2$ in which
$\pi$ has multiplicity zero. Every multiplicity of $\pi$ in $P_2$ transfers
to $P_1$. In particular no prior nonvanishing on $i(A)$ or multiplicity of
$\pi$ in these induced modules is assumed.
