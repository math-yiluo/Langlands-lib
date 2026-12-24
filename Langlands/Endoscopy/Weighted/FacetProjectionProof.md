# Levi projection of the full fixer: proof

The theorem `Langlands.Endoscopy.Weighted.Facet.projection` proves
`Facet.ProjectionStatement` from `FacetLeviProjection`. Let `J` be a
rational parabolic of the chart group \(G\) =`Y.C.G` with Levi \(L\)
(`J.L.G`, included by `J.l`) and unipotent radical \(U\) (`J.U`,
included by `J.u ≫ J.Q.p`). Let \(G_{w'}\) =`D'.compact.K` be the full
fixer of a position \(w'\). Then for \(l\in L(F)\), \(b\in U(F)\),

\[
 lb\in G_{w'} \implies l\in G_{w'} .
\]

This is the equality \(Q\cap G_{w'}=(L\cap G_{w'})(U\cap G_{w'})\),
which Waldspurger uses without proof in *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59
(2009), §5.3, just before formula (3). The Lean proof follows the usual
argument with the grading of the Lie algebra by a cocharacter defining
the parabolic. The hypotheses `WaldspurgerGood`, the rank bound,
`t.Invariant e` and the position conditions of the statement are not
used.

By `Inherited.At.full`, membership in \(G_{w'}\) is `Y.C.Fixes w'`:
zero valuation height, and for every depth \(d\) the geometric adjoint
action preserves the set \(S_d\) of vectors satisfying
`Y.C.splitBound w' d` in both directions. Here the action is over
\(K=F^{\mathrm{sep}}\) and is the monoid hom `Chart.geometricAdjoint`
(`FacetModelPieces`).

## Weight parts of the adjoint action

`Inherited.Parabolic.exists_cocharacter` gives a cocharacter
\(\nu:\mathbb G_m\to G\) with
`SubgroupFunctor.range J.Q.p = Dynamic.parabolic ν`,
`SubgroupFunctor.range J.l = Dynamic.centralizer ν` and
`SubgroupFunctor.range (J.u ≫ J.Q.p) = Dynamic.unipotent ν`. It comes
from `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` and
`isRepresentedBy_unipotent_of_isUnipotentRadical`.

In the namespace `Lie.FiniteCoordinates`, let `c` be finite coordinates
of the Lie algebra (in practice `Lie.finiteCoordinates G`). Matrices act
on the Lie algebra over a field extension \(L\) through the algebra hom
`matrixEnd` (`equiv_matrixEnd`), and `adjoint_eq_matrixEnd` identifies
the adjoint action with the matrix of `adjointRepresentation c`. The
weight part `weightPart L ν m` is the image of the weight projector
`GeneralLinear.weightProjector (ν ≫ adjointRepresentation c) m`. The
following are proved:

- `sum_weightPart`: the weight parts over the weight support sum to
  \(1\).
- `weightPart_mul`: \(\pi_p\pi_m=\pi_m\) if \(p=m\) and \(0\) otherwise.
- `weightPart_mul_adjoint_of_mem_centralizer`: a point of
  `Dynamic.centralizer ν` commutes with every \(\pi_m\). This reduces to
  `GeneralLinear.weightProjector_mul_of_mem_centralizer`. There the
  cocharacter of \(GL_n\) is conjugated to a diagonal one
  (`exists_matrix_innerIso_comp_eq_diagonalCocharacter`). Its centralizer
  is then the block Levi (`centralizer_diagonalCocharacter`), whose
  points have zero entries between distinct weights
  (`affinePointsEquiv_apply_of_mem_blockLevi`). Block matrices commute
  with the diagonal weight indicators
  (`diagonal_indicator_mul_of_blockLevi`). The step from \(GL_n\) to a
  matrix representation is
  `MatrixRepresentation.weightProjector_mul_affineMatrix_of_mem_centralizer`.
- `weightPart_mul_adjoint_mul_of_mem_unipotent`: a point \(u\) of
  `Dynamic.unipotent ν` satisfies \(\pi_m\,\mathrm{Ad}(u)\,\pi_m=\pi_m\).
  It follows from
  `MatrixRepresentation.weightProjector_mul_affineMatrix_mul_of_mem_unipotent`.
- `weightPart_lieKernelMapLinear`: the extension to \(L\) of a rational
  vector of weight \(m\) lies in the weight-\(m\) part
  (`CentralizerAdjointPosition.weightProjector_mulVec_of_mem`).

## Weight parts preserve split bounds

The chart lemmas in the namespace `Chart` are for an arbitrary chart
`C`. `splitBound_zero` and `splitBound_add` say that each \(S_d\)
contains \(0\) and is closed under addition. `splitBound_select` says
that \(S_d\) is preserved when the toral part is kept or dropped and
each root coordinate is multiplied by \(0\) or \(1\).

Distinct characters take distinct values at some geometric point of the
split chart torus. This is `exists_characterValue_ne`. For
\(\chi\ne\chi'\) some linear form \(f\) on the character lattice has
\(f(\chi-\chi')\ne0\). Since \(K\) is infinite, some unit \(u\) has
\(u^{f(\chi-\chi')}\ne1\). The torus point whose character values are
\(u^{f(\cdot)}\) exists because values of characters on a split torus
can be prescribed (`exists_torus_characterValue_eq`). Consequently
(`eq_of_eigen`) a common eigenvector of the chart torus with a root
character \(a\) lies on the root line of \(a\). Root characters are
nontrivial (`exists_root_ne_one`), and distinct roots give distinct
characters. With `expand_single` and `expand_eq_sum` this gives
`exists_select`. An idempotent \(\pi\) that commutes with the adjoint
action of the chart torus and fixes or kills all toral vectors acts on
chart coordinates \((H,z)\) by \((H\text{ or }0,\ (\sigma_a z_a)_a)\),
with \(\sigma_a\in\{0,1\}\). Hence `splitBound_of_select`: such an
idempotent preserves every \(S_d\).

For the weight parts of \(\nu\) (namespace `Inherited.Parabolic`):

- the chart torus points lie in the Levi, so in
  `Dynamic.centralizer ν` (`point_mem_centralizer`, from
  `Chart.Restricts.torus`). Hence they commute with every \(\pi_n\);
- the toral chart vectors lie in the geometric Lie algebra of the Levi
  (`expand_toral_mem_range`, from `Chart.Restricts.expand`);
- the geometric Lie algebra of the Levi is the weight-zero part
  (`weightPart_of_mem_range`). Over \(F\), the image of the Lie algebra
  of the Levi is the weight space of weight \(0\): this combines
  `mem_range_of_represented_iff` with the first part of `dynamicLie`.
  The image over \(K\) is in the \(K\)-span of the rational vectors
  (`Lie.range_targetMapLinear_le_span`), and `weightPart_lieKernelMapLinear`
  applies to each of them.

So `splitBound_weightPart` holds: every \(\pi_n\) preserves every
\(S_d\).

## The main argument

`projects` proves `J.Projects D'`. Let \(g=lb\in G_{w'}\). Write
\(A=\mathrm{Ad}(l)\), \(B=\mathrm{Ad}(b)\), \(A'=\mathrm{Ad}(l^{-1})\),
\(B'=\mathrm{Ad}(b^{-1})\) for the geometric adjoint actions, and
\(\pi_n\) for the weight parts over \(K\).

1. Heights. `valuationHeight_unipotent`: every rational character of
   \(U\) is trivial, because every homomorphism from a unipotent group
   to a split torus is trivial (`IsUnipotent.hom_eq_zero_of_isSplitTorus`).
   So the valuation height of the points of \(U\) is \(0\)
   (`valuationHeight_map`). With `valuationHeight_mul`, \(l\) has the
   valuation height of \(lb\), which is \(0\).
2. Points of \(L(F)\) and \(U(F)\) give geometric points of
   `Dynamic.centralizer ν` and `Dynamic.unipotent ν`
   (`map_mem_centralizer`, `unipotent_mem`). So \(\pi_n\) commutes with
   \(A\) and \(A'\), and \(\pi_n B\pi_n=\pi_n=\pi_n B'\pi_n\).
3. Ring identities: `sum_mul_mul_right_eq` gives
   \(\sum_n\pi_n AB\pi_n=A\), and `sum_mul_mul_left_eq` gives
   \(\sum_n\pi_n B'A'\pi_n=A'\). By `sum_mul_mul_apply_mem`, a map of the
   form \(\sum_n\pi_n f\pi_n\) preserves \(S_d\) when \(f\) does. Indeed
   \(S_d\) contains \(0\) and is closed under sums and under each
   \(\pi_n\).
4. Since \(g\in G_{w'}\), \(AB=\mathrm{Ad}(g)\) preserves \(S_d\), so
   \(A\) does. Since \(g^{-1}=b^{-1}l^{-1}\in G_{w'}\),
   \(B'A'=\mathrm{Ad}(g^{-1})\) preserves \(S_d\), so \(A'\) does. As
   \(A'A=1\), \(X\in S_d\) whenever \(AX\in S_d\).

Thus `Y.C.Fixes w' l` holds, and \(l\in G_{w'}\) by `Inherited.At.full`.
`projection` assembles `projects` into `Facet.ProjectionStatement`.
