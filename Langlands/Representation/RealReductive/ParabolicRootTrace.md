# The trace and determinant of the split component on the nilradical

Let \(P\) be a parabolic pair of a linear real reductive group
\(G\subseteq\mathbb A^\times\), with split part \(\mathfrak a\subseteq\mathbb A\)
(`P.splitPart`), restricted root spaces
\[
  \mathfrak g_\alpha=\{Y\in\mathfrak g : HY-YH=\alpha(H)Y\ \text{for all } H\in\mathfrak a\}
\]
(`P.rootSpace α`), positive roots \(\alpha\) (`P.positiveRoots`: the roots
with \(\alpha(H_0)>0\) for the regular element \(H_0\)), nilradical
\(\mathfrak n=\sum_{\alpha>0}\mathfrak g_\alpha\) (`P.nilradical`) and
\(\rho=\tfrac12\sum_{\alpha>0}(\dim\mathfrak g_\alpha)\,\alpha\) (`P.rho`).
These are the definitions of `Langlands.Representation.RealReductive.Parabolic`,
following Knapp, *Representation Theory of Semisimple Groups* (1986),
Ch. V, printed p. 132, and Ch. VII, printed p. 168.

## Results

- `ParabolicPair.splitBracket H` is the operator \(\mathrm{ad}\,H : Y\mapsto HY-YH\)
  of \(\mathbb A\), for \(H\in\mathfrak a\). The operators for different \(H\)
  commute (`commute_splitBracket`), because \(\mathfrak a\) is abelian.
- `iSupIndep_rootSpace`: the root spaces \(\mathfrak g_\alpha\), indexed by all
  linear forms \(\alpha\) on \(\mathfrak a\), are independent.
- `finite_rootSpace_ne_bot`, `positiveRoots_finite`: only finitely many
  \(\mathfrak g_\alpha\) are nonzero, so the set of positive roots is finite.
- `isInternal_nilradical`: \(\mathfrak n\) is the internal direct sum of the
  positive root spaces \(\mathfrak g_\alpha\), \(\alpha>0\), regarded as
  subspaces of \(\mathfrak n\) (`positiveRootSpace`).
- `nilradicalSplitAd X` is \(\mathrm{ad}\,X\) restricted to \(\mathfrak n\), for
  \(X\in\mathfrak a\); `coe_nilradicalSplitAd` gives its value \(XY-YX\).
- `trace_nilradicalAd`: \(\operatorname{Tr}(\mathrm{ad}\,X|_{\mathfrak n})=2\rho(X)\).
- `det_unitConjugation_nilradical`: if \(T\) is an endomorphism of
  \(\mathfrak n\) that acts by conjugation \(Y\mapsto e^XYe^{-X}\), then
  \(\det T=e^{2\rho(X)}\).

## Proof

`MinimalParabolicRhoPositive` proves independence and finiteness of the root spaces. A vector of \(\mathfrak g_\alpha\) is a common eigenvector of the commuting
operators \(\mathrm{ad}\,H\), with eigenvalue \(\alpha(H)\). Distinct forms
\(\alpha\) give distinct eigenvalue families, so the root spaces lie in
distinct joint generalized eigenspaces. Mathlib's
`Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo` makes these
independent. Since \(\mathbb A\) is finite-dimensional, an independent family
of subspaces has only finitely many nonzero members
(`WellFoundedGT.finite_ne_bot_of_iSupIndep`). Every positive root has a
nonzero root space, so the positive roots form a finite set. Independence
restricted to the positive roots shows that \(\mathfrak n\), their sum, is
the internal direct sum.

Collect bases of the positive root spaces into a basis of \(\mathfrak n\)
(`nilradicalRootBasis`). On a basis vector from \(\mathfrak g_\alpha\),
\(\mathrm{ad}\,X\) acts by \(\alpha(X)\), and conjugation by \(e^X\) acts by
\(e^{\alpha(X)}\). The second fact is the Library's
`unitConjugation_expUnit_of_commutator`: if \(HY-YH=\mu Y\) then
\(e^{H}Ye^{-H}=e^{\mu}Y\). In this basis both operators are diagonal, with
each \(\alpha\) appearing \(\dim\mathfrak g_\alpha\) times
(`two_mul_rho_apply`). The trace is
\(\sum_{\alpha>0}\dim\mathfrak g_\alpha\,\alpha(X)=2\rho(X)\). The determinant is
\(\prod_{\alpha>0}e^{\dim\mathfrak g_\alpha\,\alpha(X)}=e^{2\rho(X)}\).
