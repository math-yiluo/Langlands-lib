# Obtaining the four branches of scalar induction

`starSteps` proves [`StarStepsStatement`](StarSteps.md). It assembles the
inputs to scalar induction in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§7.2–7.6.
The Jacquet rules, the component implications in `StarStepLemmas` and the
local data in each `StarStepRow` remain hypotheses. The conclusion supplies
[`StarPacketSteps`](StarPacketFamily.md) on the given range `ok`.

## One tempered occurrence for each marked case

Choose a row for each marked case $c$. Let $H$ be the group of its key and
$H_0$ the residual group. Since `c.T.one` gives a single general linear
block $b$, `sumSingle` reduces the degree balance to
\[
  \deg H = \deg H_0 + 2\dim b.
\]
Both factors `lDim` and `arthurDim` of $\dim b$ are positive. Thus
$\deg H_0 < \deg H$, and the row gives either $H=G$ or $\deg H<\deg G$.
This places the co-tempered residual key in the domain of `U.source`.

Apply `StarSwapStatement` with the resulting assigned Aubert row and `U.J`.
`L.presents` supplies both presentations. The chosen row supplies trace
independence, exchange of the two special linear factors and the data on
infinitesimal classes. The resulting `JacquetSwap` identifies the
infinitesimal data, row, duality, tempered key, inducing group and dual
model required by `StarStepRow.lifts`. Choose this comparison and its
`StarStepLifts` once for each $c$.

## The initial case and the three chain cases

Use the row's parabolics throughout. In the **almost supercuspidal case**,
`initial` gives the scalar equation directly. Otherwise the three inductive
cases share the `derivatives` field. For the chosen Jacquet table and
occurrence, apply `rules.criterion` to `TableOcc.gen_sq` and the top
realizations. The lift `first` supplies the first derivative witness, and
`JacquetSwap.values` uses the common length parity over each Weil class to
identify the corrected generator values.

For a chain as in Lemma 7.2.3, write $m$ for the multiplicity of its bottom
block. At bottom length two the predecessor is the formal length zero.

* **(a) Absent predecessor or equal signs.** Apply `JacquetPacketAStatement`
  with the ascent rule and the lift `even` for the successful ascent with
  parameter `residualA`. This case imposes no parity condition on $m$.
* **(b) Opposite signs and odd $m>1$.** Apply `StarPacketBStatement` with
  the odd rule, the table's `Previous` comparison and the lift `odd` at
  the derivative of order $m-1$ with parameter `residualB`. Both (a) and
  (b) give `Smaller` for the same family of marked cases.
* **(c) Opposite signs and even $m>1$.** For $H=G$ reuse `L.PacketInput G`.
  If $\deg H<\deg G$, its lower-degree clause gives the relations at $H$
  for all parameters, hence for tempered ones, and by transitivity at
  every group of degree below $\deg H$. This proves `L.PacketInput H`.
  Apply `StarPacketCStatement` to this input and the `mixed` lift. Its
  second conclusion is the required `StarPacketMixed` scalar reduction.
