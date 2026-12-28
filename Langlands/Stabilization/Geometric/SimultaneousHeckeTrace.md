# A simultaneous Hecke realization for the geometric comparison

`CoefficientSystem.Resolved.heckeRealization` chooses one Hecke system
for each member of a resolved family of coefficient cases. The choice
recovers the given case and carries the descent laws. At every level
containing a finite place it also gives admissible trace data. This is
a construction for the comparison in Arthur, *A stable trace formula III*,
§2 and §9, pp. 128–131.

## Central translates

`IsUnipotentPart.globalPart` supplies a global representative for the
part of a unipotent index. Lift the component using surjectivity on
indices and take the identity point. In each representation the
difference between the identity and its image is zero, so the local
unipotence condition holds with exponent one.

Suppose the level contains a finite place \(q\). For an ordinary
unipotent index \(a\), localization at the identity and `detect_global`
give an admissible test \(f\) on which its basis distribution is nonzero.
For a bounded central class \(x\), translate \(f\) by the inverse of a
representative of \(x\). This test remains admissible by
`GlobalCentre.translateTest_mem_adm`. Evaluating the translated index
on it recovers the original nonzero evaluation by the central Jordan
law and `classTranslate_translateTest_inv`. Thus the translated part
is allowed and localization gives `admissible_translate`. The same
argument with the endoscopic basis gives `admissible_translateE`.
These results concern admissibility. Membership of the translates in
the extended elliptic index sets is a separate input.

## Data at the two kinds of levels

* `CoefficientCase.HeckeInputs` specifies the Hecke test space, centre,
  unramified character condition, central Jordan data, and, in the
  quasisplit case, regular normalization and a regular stable basis.
  Translation invariance of the test space follows from its Hecke
  description. The invariant and stable descent laws are hypotheses at
  **every** level. They use the descent of Arthur, *A stable trace
  formula II*, Proposition 2.1 and Corollary 2.2, with the additional
  central transport required outside the stable subset.
* `FiniteTraceInputs` supplies the common-level orbital formula, Weyl
  orders, matching, globality of nonzero lower orbital images and the
  two elliptic membership conditions. It also supplies `target`, the
  admissibility of the target of each nonzero lower elliptic image.
  `rangeInputs` packages the range hypotheses and `descent` combines
  the resolved elliptic and support laws with the central translate
  results. The geometric trace, Levi expansion, parabolic data, local
  weighted inputs and discrete data refer to this same case. The
  expansion inputs are those of `AdmissibleTraceConstruction`, using
  Arthur, *A stable trace formula I*, (2.8), (2.9) and Theorem 10.1.

## Choice and application

For \(q\) in the level of a member, `hasAdmissibleTrace` obtains the
range inputs for **all** members whose levels contain \(q\), then
applies `ExpansionInputs.traceData` to the chosen member.
`HeckeInputs.exists_system` substitutes the Hecke description of the
test space and transports the case, its descent laws and all its trace
witnesses together. `heckeRealization` uses this single existential
witness for each member. `heckeRealization_descent` recovers both
descent laws for the very same choice, even at a purely archimedean
level.

`comparison_at_finite_place` applies `HeckeSystem.comparison` with
`coefficientRecursion`, `coefficientRange`, `unipotentVanishing` and
`heckeCoefficientComparison`, then rewrites along the equality of cases.
It obtains both the unipotent and elliptic comparisons for a member
whose level contains \(q\). Comparison at a purely archimedean level
requires a separate return argument.
