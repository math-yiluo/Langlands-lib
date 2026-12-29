# Replacing the endoscopic element by its inverse

`Weil.deltaZeroInverseDatum` proves
[`Weil.DeltaZeroInverseDatumStatement`](WeilNormalizationStatements.md).
For standard endoscopy with quasi-split $G$ over a nonarchimedean local field,
fix [Weil transfer data](WeilRelativeStatements.md) and a strongly regular
$\gamma_G$. At the same pair $(\gamma_H,\gamma_G)$, let $c$ and $c'$ be
admissible choices for $D=(H,s,\xi)$ and $D'=(H,s^{-1},\xi)$ respectively.
Then
$$
\Delta_0(D',c') = \Delta_I(c)^{-1}\,\Delta_{II}(c)\,
  \Delta_{III_1}(c)^{-1}\,\Delta_{III_2}(D,c)\,\Delta_{IV}(c).
$$
This is the ordinary comparison for $\Delta'_0$ before multiplication by
the Whittaker normalization scalar. Kottwitz–Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer*, [§5.1, pp. 12–13 and §5.5,
p. 15](https://arxiv.org/pdf/1201.5658v1), explain the inverse datum in standard
endoscopy and define the pinned factor, respectively.

## An admissible choice for the inverse datum

`IsInverseDatum` identifies the subgroup $\mathcal H$ of $D'$ with that of
$D$. All the fixed Weil transfer data carry over, including the pinned dual
group of $H$. Change only $s_T$ in $c$ to $s_T^{-1}$ to form a choice $b$.
The dual torus embedding sends the new element to $s^{-1}$ by multiplicativity.
The construction of $\Delta_{III_2}$ uses the datum only through $\mathcal H$
and leaves the $\chi$-data and both splittings intact. Thus its original
witness also works for $b$.

For a fixed cohomology class $y$, the lemma `inverse_pairing` gives
$$
\langle y,\kappa^{-1}\rangle = \langle y,\kappa\rangle^{-1}.
$$
Indeed, the projection to the component group of the fixed dual torus and
the duality isomorphism in `torusDuality` both preserve inverses. Restriction
of $s_T$ to the dual of $T_{\rm sc}$ also commutes with inversion. Keep the
splitting class and the invariant class and invert their dual arguments.
For `IsDeltaIValue` this gives the inverse value directly. For
`IsDeltaIIIOneValue` a value $v$ means the pairing is $v^{-1}$, so the new
pairing is $(v^{-1})^{-1}$, exactly the witness for the new value $v^{-1}$.
These two witnesses finish the proof of admissibility of $b$.

## Comparison with arbitrary choices

`Weil.deltaIChoiceValueEq` identifies the first new witness with the chosen
value. `Weil.choiceCentralizerLeTorus` gives the centralizer inclusion needed
by `deltaIIIOneValueEq` for the second. The terms $\Delta_{II}$ and
$\Delta_{IV}$ are definitionally unchanged. Finally,
[`Weil.deltaZeroIndependence`](WeilRelativeIndependence.md) for $D'$ identifies
its entire product at $c'$ with the product at $b$. No termwise comparison
between arbitrary $c'$ and $b$ is needed.
