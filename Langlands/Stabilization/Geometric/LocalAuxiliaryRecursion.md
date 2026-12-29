# The compact difference on an auxiliary Levi

James Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, pp. 36–38, uses the compact supplementary distribution on the
auxiliary group to construct the compact variant in (3.9). Here the
compact difference has two terms, the ordinary compact integral on the
transfer of the auxiliary argument and the individual endoscopic compact
integral. The module gives conditions on the two recursions that suffice
for the support and translation laws of their difference.

For a lifted central element `z`, `AuxiliaryProjection.pull` multiplies
the pullback of a source orbital class by the source character at
`P.lift z` and the inverse auxiliary character at `z`. `CompactFamily`
requires the regular domain to be closed under that shift, the integral
on a shifted argument to agree with the integral on the pulled-back
input, and each fixed compact input to have compact support modulo the
lifted centre, measured using `AuxiliaryHeight.regularFibre`.

* `CompactFamily.ordinary` evaluates the ordinary integral on the dual
  transfer of the regular auxiliary evaluation. It assumes this value
  is computed by a specified group of the triangular recursion, with a
  test map that intertwines the pullbacks. The ordinary translation and
  support lemmas give the two required laws.
* `CompactFamily.individual` uses a recursion for the compact rows at
  each group of a stable system. The hypotheses include descent at the
  lower terms and at the groups in the endoscopic sum. Transfers must
  agree with pullback after stable projection. The individual translation
  and support lemmas then apply to `EndoscopicFamily.compactIntegral`
  with all its coefficients.
* `CompactFamily.sub` uses linearity and the union of two compact sets,
  one for each term at the same input. `CompactFamily.covariance` moves
  the two character scalars outside the linear form after restriction
  to the stable geometric subspace.
* Given the computation of the modified regular value on the projected
  height slice, `CompactFamily.projected` constructs the `CompactRow`
  of `LocalAuxiliaryProjectedSupport`. Its support on a height section
  follows under the additional hypotheses of `CompactRow.bounded`.

The formulas identifying the compact modifications and the translation
laws for the original weighted integrals are inputs to this reduction.
