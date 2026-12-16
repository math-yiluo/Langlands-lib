# Consecutive degrees for a free exterior module

`Langlands.Algebra.ExteriorAmplitudeStatement` isolates the algebra behind the
amplitude estimate in Ngô §7.4. Let `V` be finite-dimensional over a field `F`.
Let `M` be a nonzero free left module over `ExteriorAlgebra F V`, with compatible
`F`-module structure. Suppose the integer-indexed subspaces `G n` together span
`M` and each generator `ι v` sends `G n` into `G (n - 1)`. Then for some `n` all
of `G n, G (n - 1), …, G (n - finrank F V)` are nonzero.

This formulation only uses the spanning property of a grading. It does not
require the subspaces to be independent or the free basis to be homogeneous.
Indeed, the product of the generators attached to an ordered basis of `V` is
nonzero in the top exterior power. Freeness and nontriviality give a faithful
action, so the product acts nontrivially on at least one of the spanning pieces.
Every intermediate step of this action then gives a nonzero piece, with degree
decreasing by one each time. In dimension zero the product is the unit.

For Ngô the generators come from the Tate module of the abelian quotient and
have degree `−1`. Its dimension is `2(d − δ)`. When the nonzero pieces are
precisely the finite occurrence set of a support, the two ends of this interval
give width at least `2(d − δ)`. The geometric module, its freeness and the
identification of the occurrence set are separate inputs to that application.

## Sources

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed pp. 117–118
  (§§7.4.1–7.4.4) and p. 121 (deduction of Proposition 7.3.2 from 7.4.10).
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Ngô, *Decomposition theorem and abelian fibration*, [N.II.C.2], printed
  pp. 259–260 of *On the Stabilization of the Trace Formula*, vol. 1,
  Proposition 4 and the ensuing interval argument. The statement here needs
  one such interval. `stabilization-trace-formula-2011-vol1`, SHA-256
  `df17819d08fa315f22eadec970923f62a3301080fbca37739a1a4fd457a8e44e`.
