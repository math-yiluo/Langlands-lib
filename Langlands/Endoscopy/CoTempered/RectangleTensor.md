# A Jacquet multiplicity bound for a rectangle

Let $A$ represent a supercuspidal class $\rho$ of rank $r$ over a
$p$-adic field $F$. For a word $x$ of $m$ nonnegative integers, `tensor`
is the external tensor product of $\nu^{x(k)}A$ on the Levi with $m$
blocks of size $r$, where $\nu=|\det|_F$. If $m>0$ this representation
is irreducible by `glCuspidalTensor`. Moreover, equivalent tensors have
identical words. Restrict to the subgroup in each individual block,
recover an equivalence of its factors by `nonempty_equiv_of_factor_actions`,
and use `eq_of_segmentFactor_equiv` to recover the exponent.

## The bound

Take $b$ segments of length $d>0$, with bases
$\nu^{b-1}\rho,\ldots,\rho$, and put $m=bd>0$. Let $D$ be the ordered
product datum of their segment heads. The hypotheses in `upper_count`
specify the size $dr$ of each block and these bases, so each segment
has rank $r$ and length $d$. Index the rows by increasing initial
exponent $j$, reversing the block order. Suppose that

$$
  x(k)=j+d-1 \quad\Longrightarrow\quad k\ge dj
  \qquad (0\le j<b).
$$

Then the multiplicity of `tensor T ρ.rank_pos A x` in the normalized
upper Jacquet module of the induced representation of $D$, for the
uniform Levi above, exists and is at most one. This internal criterion
applies in particular to the reverse of the increasing reading of
either rectangle in `RectangleWords`. In such a reverse reading each
row starts with its largest exponent and all preceding rows have
strictly smaller maxima.

## Proof

Apply `padicGeometricLemma` and evaluate its filtration on the tensor
of the segment heads. A geometric piece vanishes if any part of its
source refinement has size indivisible by $r$. Indeed each head is a
quotient of its segment induction, so the corresponding Jacquet module
vanishes by `segment_induction_subquotient_jacquet_subsingleton_of_not_dvd`.
This kills the refined tensor and hence the geometric piece (`piece_zero`).

In each remaining piece the source rows split into $d$ blocks of size
$r$. In `head_jacquet`, identify the refinement shape of one row with
the uniform shape. Apply the quotient case of `segmentFullJacquetFormula`
to get the descending tensor. The isomorphisms `nonempty_cast_iso`
identify the twists of a representative of the segment base with
the required twists of $A$.

Write $e$ for the placement of `RectanglePlacement`. In `piece_tensor`
define the word $y$ by $y(e(j,i))=j+d-1-i$ using the inverse of $e$.
At each refinement index this gives exactly the exponent furnished by
`head_jacquet`. Thus `UniformJacquetTensorPiece.pieceEquiv` identifies
the whole piece with the tensor of $y$.

Delete the vanishing terms by `zeroFactorDeletionTheorem`. The remaining
terms are irreducible, so `finiteFamilyFiltrationMultiplicity` counts
the indices whose tensors are equivalent to the tensor of $x$. At any
such index, $y=x$, whence $e(j,0)\ge dj$ by the hypothesis. The lemma
`eq_of_row_bounds` now identifies any two matching minimal representatives.
The filtration enumerates these representatives without repetition,
so the count is at most one.
