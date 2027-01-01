# From graded generators to the ordered matrix criterion

`PacketTable.Transfers.orderedGradedImage` proves the two implications of
[`OrderedGradedImageStatement`](OrderedGradedImage.md). Write $P_e$ for
the projection of `F.projected` onto one elliptic coordinate $e$. The
first implication gives generators of $P_e$ by descent along the
[Levi filtration](../SimultaneousTransfer/Filtration.md). The second uses
generation by pure classes in a `GridChart` to prove
[`GridSpan`](OrderedImage.md). The chart, the transfer and image theorem,
regular determination and the generation hypothesis are inputs to this
second implication.

## Descent at one elliptic coordinate

Let $V$ be the subspace of fixed stable cuspidal classes at $e$. First
$V\subseteq P_e$. Extend $q\in V$ by zero away from $\mathrm{top}(e)$.
Injectivity of `F.top` makes every other top entry zero. The fields
`proper` and `top_iff` ensure that every relevant pair entry is also zero.
At $e$ both the relevant and the auxiliary restrictions vanish by
cuspidality. At other elliptic indices they vanish by linearity. All entries
are fixed, so this extension is simultaneous.

Set $U=\operatorname{span}_{\mathbb C}(S\cap P_e)$. We prove by induction
on $n$ that any simultaneous family $y$ satisfying `targetBelow n` has
$y_{\mathrm{top}(e)}\in U$. At $n=0$ all proper entries vanish.
[`forgetLevis_mem_cuspidalTarget`](../SimultaneousTransfer/FilteredImage.md)
places the chosen entry in $V$. The bottom clause of `GradedGenerators`
places it in the span of $S\cap V$, which lies in $U$.

Suppose $y$ is below $n+1$. Its degree $n$ tuple is stable cuspidal by
`TargetLeading` and fixed by simultaneity. Consider the submodule
`boundedLifts` of simultaneous families below $n+1$ with chosen entry in
$U$. Its image under `coordinates n` contains every generator in the
second clause of `GradedGenerators`, since each generating family has
chosen entry in $S\cap P_e$. The image therefore contains the whole degree
$n$ tuple of $y$. Take a lift $z$ in this submodule. For every label of
degree $n$, `representative` ensures that its entire fiber occurs in the
tuple. Thus $y-z$ vanishes in degree $n$, and both families vanish in
higher degrees. Apply induction to $y-z$ and add back the chosen entry
of $z$. Finally `bounded` gives a single bound above every proper degree,
so this proves $P_e\subseteq U$, namely `GeneratedAt`.

## Detection by the diagonal

Let $E$ be the linear map `gridEval` evaluating a stable class at the
chart point for each pair of orbital parameters. The lemma `grid_transfer` proves
\[
 q\in P_e \quad\Longleftrightarrow\quad
 \bigl(\delta\mapsto E(q)(\delta,\delta)\bigr)\text{ is attained}.
\]
Choose the transfer $T$ from `NonarchimedeanStatement` and use its range
equality with `F.projected`. If $q$ is the $e$-entry of $T(x)$, take a
source test representing $x$. The transfer equations give the diagonal
values on the chart's regular indices, and `GridChart.source` gives
attainment by a supported test. Conversely `GridChart.source` turns an
attained diagonal into a test for the diagram's source rows. Transfer of
this test agrees with $q$ at every regular index by `GridChart.covers`.
[`Matching.Determines.eq_of_eval_eq`](../SimultaneousTransfer/TransferDescent.md)
gives equality in the stable quotient.

## Rectangles from pure classes

For a matched test $k$ in `connectedProducts`, `GridChart.tests` supplies
$q$ with $E(q)=\mathrm{grid}(k)$. Matching gives attainment of the
diagonal, hence $q\in P_e$. Pull back the span in `GridSpan` along $E$.
By `GeneratedAt` it suffices to prove membership in this preimage for
each pure $z\in P_e$.

The matrix $M=E(z)$ is the grid of a single pair of tests, hence of a
member of `connectedProducts`. The [tensor evaluation formula](../../HarmonicAnalysis/Distribution/TensorProduct.md)
`Distribution.tensor_apply_tensor` writes $M(i,j)$ as a product of one
value depending on $i$ and one depending on $j$. Consequently
\[
 M(\delta,j)M(i,\delta)=M(i,j)M(\delta,\delta).
\]
The diagonal criterion supplies a source test for the diagonal rows.
Multiplying this test by $M(i,j)$ gives the row values on the right by
linearity. Applying `GridChart.source` again proves `Rectangular`, even
when the scalar is zero. Thus the rectangular generators alone suffice
for the claimed span.
