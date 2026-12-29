# Elliptic coordinates of the two top germs

Arthur, *A stable trace formula III*, §3, p. 31, compares the two
coefficients in (3.3) at a central translate of an elliptic unipotent
basis element. The regular input is modelled on Arthur, *On the transfer
of distributions. Weighted orbital integrals*, Proposition 10.3(a),
pp. 102–104. It concerns cuspidal tests and points elliptic in the
Levi and regular in the ambient group. For the central deformation
compare Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.7.4, (3)–(4), p. 404. They separate a maximal
logarithmic germ from the constant term for arbitrary tests. Here
we restrict to cuspidal tests. Their normalized constant term on
the proper Levi is zero, so each induced contribution vanishes
individually.

`EllipticUnipotentGermComparisonStatement` is a conditional reduction
over a nonarchimedean local field of characteristic zero. It applies
to the identity twist and allows general source spaces. Let $M$ be a
proper Levi in $X$, with comparison data $C$ and germ centres $D$ and
$U$ on $M$ and $X$. The hypotheses are as follows.

* The two sources have coherent measures, Levi covers (finite for $X$)
  and the indicated `RowLaws`. For each chart of the cover of $M$,
  `HasInducedComparisonRows` supplies `InducedRows`, including the
  normalized constant term and the descent and transfer data.
* The two local induction hypotheses concern weighted comparison and
  the comparison of germ pairs. The regular weighted identity is
  assumed on `X.elliptic` only at ambient-regular points elliptic in $M$.
* The two weighted integrals have the specified equisingular expansion.
  The span of `cuspidalComparisonGenerators` contains the distributions
  on $D$. These generators admit both central deformations with common
  intermediate terms. This generation condition is where the central
  case enters.
* `PairedGermExpansion` gives the two developments with top maps
  $g^E,g$ and the indicated family of intermediate pairs.

On a common neighbourhood for the equisingular input filter at $D$,
and hence on the ambient-regular input filter, the difference
$(g^E-g)(\delta)$ belongs to `parabolicFibre` at $U$. For **every**
basis of the distribution space at $U$ and every subset of its indices
whose vectors span a space containing this induced subspace, the two
coordinates agree outside the subset. With a central translate of the
unipotent fibre and the induced part spanned by the nonelliptic
indices, these are precisely the elliptic coordinates. The identification
of a particular basis, generation by central deformations, and the
regular cuspidal identity are separate geometric inputs. The reduction
uses no global comparison result.
