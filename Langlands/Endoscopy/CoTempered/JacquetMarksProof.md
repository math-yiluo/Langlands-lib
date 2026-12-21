# Comparing the marked duals from a fixed tail

`jacquetMarks` proves [JacquetMarksStatement](JacquetMarks.md). It uses
`JacquetAmbient.mark` on each side with the given laws and derivative inputs.
The resulting marks retain the summands `c.y.2` and `b.y.2`, so their duals
are precisely the two occurrences compared by [JacquetRun.Transport](JacquetRun.md).
The same pair of marks works in both cases.

Both comparisons concern odd GL length with the GL label absent from the
original inducing parameter. In this situation the GL label differs from the
removal label $\rho$, since `StarChain.mem` places $(\rho,d)$ in that parameter
at the bottom length $d$.

## Detecting the second summand

Write $a$ and $b'$ for the ambient classes of the two summands and $N_e$ for
the negative Jacquet operator at length $e$. Given the embedding for the case
at hand, `embeddingCoefficient` applies the first conclusion of
[JacquetWordStatement](JacquetWord.md), using the chain bound $2\le d$.
The embedding's `source` and `target` identify the initial and final classes,
so the coefficient of $[b']$ in

$$
N_{d+2s}\cdots N_{d+2}\,N_d^k [a]
$$

is nonzero. The higher factors form the identity when $s=0$. This specific
coefficient suffices for the ambient implications of `Transport`.

* In case (a), take $k=m$, the bottom multiplicity, and $s=(t-d)/2$ for
  top length $t$. By induction on $s$, `applyWord_eq_string` identifies the
  operator with `JacquetRun.string`. At zero both reduce to $N_d^m$.
  At a successor, associativity places the new factor on the left of the
  previous string. Transport identifies **every successful ascent** from the
  first marked dual with the second marked dual.
* In case (b), take $k=m-1$ and $s=0$. Unfolding `MixedTail.rise` leaves
  just the undivided power $N_d^{m-1}$. With `Previous`, transport gives
  the stronger conclusion that the predecessor **exists** and equals the
  second marked dual.

The orders come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.4–7.5,
pp. 129–132 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Their embeddings on pp. 129 and 131 concern the inducing members, with
$d=2x+1$ and $t=2y+1$. The Lean comparison takes the corresponding embedding
for the marked ambient summands as a hypothesis in each branch. It also
assumes the Jacquet word implication and transport to the dual occurrences.
