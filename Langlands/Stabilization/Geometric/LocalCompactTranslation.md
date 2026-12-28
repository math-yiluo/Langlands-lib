# Translation through the compact recursions

The regular formulas for the supplementary distributions in §3,
pp. 32–33 and 36–38 of Arthur, *A stable trace formula III. Proof of
the main theorems*, involve compact modifications and a prescribed
central character. To use compact tests cut out at different heights,
one needs control of the effect of a simultaneous shift of the geometric
argument and the test. This module derives that control from the
recursions used for support in `LocalSourceRecursion`.

`CompactRows.Translation` specifies a single shift `σ` and linear pullbacks
on tests and orbital classes at each group. The original weighted
integrals at `σ i` must be the original integrals at `i` on the pulled-back
test. The maps `cφ` must intertwine the two pullbacks. The identity on the
diagonal identifies the class of the pulled-back test. The maps may
incorporate scalar character factors.

* `Translation.ordinary` applies `CompactSystem.recursion_unique`. Pulling
  back the input to each compact integral gives a solution of the same
  triangular recursion as shifting its geometric argument.
* `Translation.Lower` requires descent of the lower subtractions to
  stable classes and a compatibility of transfer with pullback at each
  proper term. The compatibility is tested after stable projection of a
  pulled-back representative. `Translation.principal` expands the
  subtraction and inducts on the dimension in the stable system.
  In each proper term the induction hypothesis gives the pullback of
  the chosen lift. Lower descent and the transfer compatibility replace
  it by the class of the transfer of the pulled-back test. This proves
  the formula on ordinary inputs even without descent at the top.
* `Translation.stable` also assumes descent at the group being evaluated.
  It gives the formula on any two stable classes related by pullback and
  projection. `Translation.individual` applies this to every summand in
  `EndoscopicFamily.compactIntegral_apply`, with the transfer and
  coefficient of that summand.
* `endoscopic_translate` uses `Computes` on two presentations by Levi
  transfers. Equality for each individual integral implies equality
  for the endoscopic integral on the original source. The two
  presentations need only represent their respective arguments and
  satisfy the individual equalities.

These are conditional identities. The translation of the original
weighted integrals, the identities of the test maps and the applicable
stable descent assertions must be supplied for each application.
