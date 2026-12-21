# The pinned even orthogonal action on Levi charts

`Langlands.Endoscopy.ClassicalTits.Even.actionStatement` proves
`Even.ActionStatement` of `TitsEvenAction`. The proof computes the rational
representatives and their actions in the charts specified there. It works
for each splitting field and root in the statement.

## Block charts

Write $W(r)$ for the splitting basis at the root $r$, $N(b)$ for the
pinned split matrix, and $E(z)$ for the rational component representative,
identity at zero and the distinguished reflection otherwise.
`decompose` in `TitsEvenActionRelative` removes the last sign change from
$a$ to obtain a signed permutation $b$ that fixes every residual axis.
The rational representative is
$$g = E(z)N(b).$$
Since $b$ fixes the last axis with positive sign, $N(b)$ commutes with
$W(r)$. The reflection interchanges the two middle split columns, so after
extension of scalars `E_read` gives $g W(r)=W(r) N(a)$. By `mem_of_read`
in `TitsEvenActionMatrix`, this is an orthogonal point with precisely the
prescribed readout. Its determinant is one exactly when
$B.\mathrm{parity}+z=0$, by `block_parity`.

`TitsEvenActionBlocks` compares the pinned GL action with the symplectic
one by a diagonal correction that commutes with the source GL factors.
`TitsEvenActionCharts` identifies the remaining matrix entries with the
residual isometry, on whose coordinates $N(b)$ acts by a scalar.
Thus conjugation by $g$ induces `B.act` on the GL factors and conjugation
by the residual component representative on the remaining factor.
This gives `block_full`.

## Wing charts

The source root $w$ maps to $r$. For the target root $w'$ the prescribed
sign $o$ gives $W(w')=E(o)W(w)$. As the completed cuts leave no residual
axes, $a$ already satisfies the split block correspondence. The rational
representative is
$$g = W(w')N(a)W(w)^{-1}.$$
The wing basis calculation in `TitsEvenActionWing` shows that it conjugates
the two charts by `B.act`. Over the splitting field its readout is the
pinned matrix of `changeLast o a`. The change of last sign adds $o$ to
the flip count modulo two. Applying the same orthogonality and determinant
criterion proves `wing_full`.

## Connected lifts on one flag

`block_exists` and `wing_exists` give permutations relative to the required
Levi levels. For a signed block permutation $D$ the block construction
chooses $z=D.\mathrm{parity}$, so the two contributions to the flip count
cancel modulo two. For a wing chart the two roots agree and the assumed
even block parity suffices. In each case the chosen full orthogonal point
therefore lies in the special group.

The signed action on the GL coordinates is surjective, as is the residual
automorphism where present. Since each chart parametrizes the Levi,
conjugation by the constructed point maps that Levi onto itself. `lift_chart`
uses both inclusions to obtain a lift with this same representative.
The full and connected readouts agree on it, and the chart conjugation
identities yield `IsEvenBlockLift` and `IsEvenWingLift` respectively.
