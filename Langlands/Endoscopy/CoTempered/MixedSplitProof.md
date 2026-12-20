# The signed comparison at the marked mixed summand

`Langlands.Endoscopy.CoTempered.mixedSplit` proves
[`MixedSplitStatement`](MixedSplit.md). It gives the smaller packet's
comparison in the proof of AGIKMS Lemma 7.6.2, p. 135, using the description
of the induced summands in Lemma 7.6.1, pp. 133–135. The action, sign and
rank implications and the inputs they require remain hypotheses.

## Matching the occurrences

Write $j_x$ for `N.matchOcc j` and $a$ for its label at the unhatted key
$x$. Apply [MixedActionStatement](MixedAction.md) with the given head,
realization, Aubert, finite order and (A-LIR) implications. Its conclusion
`R.Acts P N` supplies the action for every word. In particular the scalar
for `P.flipAll` on the marked summand is the sign of $j_x$ at
$u=P.\mathrm{component}(P.\mathrm{flipAll})$.

The residual label comparison at $i_0$ now gives an occurrence $k$ at the
hatted key $y$ and a summand $l_0$ above $i_0$ in the inner induction.
Put $q=L.\mathrm{matchOcc}(i_0,l_0)$. The label of $k$ equals both
`C.J.ambient` applied to $a$ and the head `C.V.quotient` at $q$. This
proves the required head identity. The same comparison gives multiplicity
one for the label of $k$ and the sign identity
$$
  \langle s,k\rangle_y=\langle C.U.\mathrm{erase}(s),q\rangle_b.
$$
Since `T.dual` takes the ambient dual of $a$ back to $a$, the pair $k,j_x$
satisfies the label condition for the sign comparison from $y$ to $x$.
Only the multiplicity at $k$ is needed here.

## The gamma quotient and its value

Let $X=Y.X$, let $X_+$ omit its last occurrence, and write $G'$ for that
last entry and $A'$ for the mixed entry at `Y.k.castSucc`. Denote
`MixedCross.sign` by $e$. Apply [MixedSignStatement](MixedSign.md) with
`Y.base`, common parity, temperedness away from the mixed entry, the two
paired packets, and independence and ECR2 at $x$. The minus sign and the
whole and plus operators come from `ops`. With the transition, cross and
pairing implications this gives a holomorphic extension at zero of
$$
  \frac{e(X)}{e(X_+)e((G'))}\,
  \frac{\gamma({}^c\widehat{G'},(A')^A)(z)}
       {\gamma({}^c\widehat{G'},\widehat{A'})(z)}
  \quad\text{with value}\quad
  \frac{\langle T.\mathrm{move}(s),j_x\rangle_x}{\langle s,k\rangle_y}.
$$
The hat exchanges the two $\mathrm{SL}_2$ factors and the superscript $A$
places the diagonal restriction in the Arthur factor. The diagonal factor
is in the numerator because this is the unhatted over hatted pairing for
the smaller packet. The comparison between the two ranks in the statement
of Lemma 7.6.2 uses the reciprocal gamma quotient.

[MixedRankStatement](MixedRank.md) applied to `diag` identifies the first
fraction with `correction` at `M.gl` on `natBlocks (M.extend M.diagonal)`.
The helper `MixedCross.ratio_congr` first identifies the two dimensions,
then turns the heterogeneous equalities `Y.mixed` and `Y.gl` into ordinary
equalities. This replaces $A',G'$ by $A_0,G$ in the entire function of $z$,
without evaluating any individual gamma factor at zero. Finally,
$T.\mathrm{move}(s)=u$ and the sign identity at $k$ give the desired value
for the same $l_0$ that determined the head.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §7.6, pp. 133–136, literature ID
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
