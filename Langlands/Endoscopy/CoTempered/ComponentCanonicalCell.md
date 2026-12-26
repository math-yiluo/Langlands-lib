# One set of data for repeated stable cells

This is an internal construction for the comparison of induced terms motivated
by AGIKMS, Appendix B, Proposition B.3.2(2a). Different target faces can give
the same refinement. To compare their contributions we construct the
[`CellData`](ComponentCommonCell.md) using only that refinement and the inducing
data.

Let $p:Q\to L$ be the inducing projection, $\chi$ the inducing character,
$F=wQw^{-1}$ and $R=M\ltimes V$ a closed refinement with $M\le F$ and $F$
closed. Write $\pi:R\to M$ for the projection. The data of `canonicalCell`
are $w,R$ and the following three entries

$$
 U=p(Q\cap w^{-1}Vw),\qquad
 z(x)=p(w^{-1}\pi(x)w),\qquad
 \delta(x)=\Delta_{R,F}(\pi(x))\chi(z(x)).
$$

Here $\Delta_{R,F}$ is the [relative character](ComponentRelativeCharacter.md)
on $M$. In particular the entries use no choice of a target face.

For `canonicalCell_atFace`, take a stable cell for $P_s=M_s\ltimes U_s$
satisfying the [refinement conditions](ComponentRefinement.md). Assume that
$M\le M_s$, $U_s\le V$ and

$$
 V\subseteq (M_s\cap w(\ker p)w^{-1})U_s .
$$

Assume also that the left quotient by $R$ is compact, $V$ is a limit of
compact subgroups, $p$ is continuous and $\chi$ is
[positive and smooth](ComponentRadical.md). The construction gives
`CellData.AtFace` under the topological hypotheses in the Lean file.

* `projectedRadical_eq` replaces $V$ by $U_s$ in $U$. Indeed, if
  $wqw^{-1}=mu$ is a factorization as above, multiplication of $q$ on the
  left by $(w^{-1}mw)^{-1}$ preserves $p(q)$ and brings its conjugate into
  $U_s$. The reverse inclusion uses $U_s\le V$. The character is trivial
  on $U$ by compact subgroup containment in the intersection inside $Q$.
* `CellData.Refines.point_eq_levi` uses the same product to show that the
  projected source point kills $V$. It therefore factors through $\pi$,
  and projection onto $M_s$ fixes the elements of $M$.
* `CellData.Refines.ratio_eq_projection` factors the relative Haar ratio
  through $\pi$ by positivity and compact subgroup containment. On $M$ the
  relative character formula identifies the two factors.

`CellData.Refines.atFaceOfProjection` packages these proofs for any entries
given by the displayed formulas. Specializing it to `canonicalCell` takes
all three equalities by definition.
