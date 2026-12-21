# The full even orthogonal group in matrix coordinates

`Langlands.Endoscopy.ClassicalTits.Even.fullComparison` proves
[`FullComparisonStatement`](TitsEvenFull.md). For every p-adic field $F$,
$m\ge 0$ and $d\in F^\times$, a single isomorphism

$$e\colon \texttt{EvenOrthogonal.full}\ m\ d \longrightarrow
           \texttt{fullPoints}\ m\ d$$

respects the matrix entries, the special orthogonal subgroup, the reflection
$\epsilon$ and the parabolic and Levi subgroups of every standard flag.
The argument uses characteristic zero, obtained for $F$ from the embedding
of $\mathbb Q_p$.

The conventions come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Section 1.2, pp. 16–17, uses stability of the connected parabolic under
the normalizer of the Borel pair to decide whether to extend **both** the
parabolic and the Levi. Section 1.7, p. 24, uses $\epsilon$ in the lift of a
determinant $-1$ relative element. In the [rational model](EvenOrthogonal.md)
the sign change of $y$ exchanges the split coordinates $x+ry,x-ry$ for
$r^2=d$, giving the middle swap of §A.3, pp. 140–141.

## Constructing the isomorphism

Use `Comparison.rep` from [EvenOrthogonalLeviProof](EvenOrthogonalLeviProof.md).
It sends $g$ to its matrix reindexed along `coordEquiv m` on both axes.
By `rep_apply`, the entry at $(\mathrm{coord}(i),\mathrm{coord}(j))$ is
`EvenOrthogonal.matrix g i j`. The same reindexing takes the rational Gram
matrix to `gramUnit m d`. Thus preservation of the form puts the image in
`fullPoints m d`, whose defining equation is $X^t J X=J$ for that Gram
matrix $J$. Conversely, reindexing an element of `fullPoints` back gives
an invertible matrix preserving the rational Gram matrix. `Comparison.realize`
produces its isometry. Together with `rep_injective` this proves
`exists_fullEquiv`.

On the determinant-one subgroup, `rep_mem_points` gives inclusion and
`exists_rep_eq` gives surjectivity onto the special matrix group. Injectivity
of `rep` identifies its entire preimage (`map_special`). Evaluating the
reflection on coordinate vectors gives a diagonal matrix, with $-1$ only at
`coord m (.inr none) = mid' m`. This proves `rep_epsilon`.

## Comparing the flag subgroups

Put $t=$ `stableFlag s`. When the last common cut is $m$, the
[standard flag theorem](EvenOrthogonalStandardFlagProof.md) shows that
erasing the wing changes neither connected subgroup. Otherwise $t=s$.
Consequently for $g\in\mathrm{SO}$, `rep_mem_parabolic_iff` and
`rep_mem_levi_iff` applied to $t$ give

$$e(g)\in\texttt{fullP}\ s \iff g\in P^\circ(s),\qquad
  e(g)\in\texttt{fullM}\ s \iff g\in M^\circ(s).$$

To extend these equivalences, `map_flag_subgroups` uses the two cases of
[`parabolicComponentStatement`](EvenOrthogonalParabolicComponentProof.md).

* **Stable.** There is no wing or the last common cut is $m$. In either
  case $t$ has no wing, so `basis t` is the identity. The diagonal matrix
  $e(\epsilon)$ lies in `fullM s` and hence in `fullP s`. Both rational
  subgroups contain $\epsilon$, and their intersections with $\mathrm{SO}$
  are the connected subgroups. By [the determinant decomposition](EvenOrthogonalComponentProof.md),
  each element outside $\mathrm{SO}$ is $z\epsilon$ for $z\in\mathrm{SO}$.
  Cancelling the reflection on the right on both sides reduces membership
  to the comparison for $z$. This includes $m=0$, where the last common
  cut is zero.
* **Unstable.** The wing is present and $t=s$. The rational groups are
  $P^\circ(s)$ and $M^\circ(s)$. It suffices to show that $e(g)\in\texttt{fullP}\ s$
  forces $g\in\mathrm{SO}$, since the block Levi is contained in the block
  parabolic. This is `special_of_unstable`.

For the latter implication, conjugating into `basis s` gives a block upper
triangular matrix. Its inverse belongs to the same block parabolic. Thus
both matrices send each initial coordinate space at a cut into itself,
so each such space is preserved with equality. `Comparison.spaces_iff`
transports these equalities to the rational flag (`preserves_spaces`).

Now use the [paired wing basis](EvenOrthogonalWingLeviProof.md).
`Wing.spaces` and `Wing.upper_iff` give the left column condition
`Wing.Upper`. In particular, the entire left half is invariant. Write

$$R(g)=\begin{pmatrix}A&B\\0&D\end{pmatrix},\qquad
  A' = R(g^{-1})_{11}$$

for the matrix `Wing.rep` and the upper left block of its inverse.
The paired axes give $D=(A')^t$ by `Wing.rep_dual`. The upper left block
of $R(g^{-1})R(g)=1$ gives $A'A=1$. Hence

$$\det g=\det A\det D=\det(A'A)=1.$$

This proves `special_of_wing_upper` without assuming that the isometry
already lies in the special group. `map_of_components` turns the two
membership comparisons into the claimed images under $e$.
