# Reduction along a central extension

Arthur, *A stable trace formula II*, §2, pp. 18–22, compares coefficients
upstairs and downstairs in (2.1)–(2.4). `ZExtensionReduction` organizes
the inputs for applying this argument to the two noncentral assertions.
The upper group has simply connected derived group. Its central torus is
the preimage of the lower one, and its character and tests are pullbacks.
The geometric correspondence of labels, reflection of admissibility for
tests, variation upstairs and the Weyl condition are explicit inputs.

`root` uses the **same** extension, test equivalence, distribution bases
and two coefficient families of a solution as the elliptic transport.
It places them, together with the two noninvariant forms, in a pair for
Levi induction.

* `reflect` starts with a nonzero evaluation of the upper basis element.
  Variation preserves that evaluation on an admissible test. Pulling the
  test back through the equivalence gives a nonzero lower evaluation.
  Localization forces the support to meet the required locus, and Weyl
  constancy gives admissibility of the whole lower label.
* `extraction` combines reflection with the two support bounds from the
  coefficient recursion, obtaining the extraction hypotheses at the root.
* `reduce` applies `InvariantLeviTransportStatement` to obtain equality
  of the invariant elliptic forms there. The proper endoscopic comparison
  and transport of noncentral labels then carry both upper assertions to
  the lower group.

This is a conditional reduction. It needs the Levi induction theorem,
expansions, kernel and weighted integral identities, extraction at the
other indices, the extension and elliptic transport data, and the upper
noncentral comparison. It does not construct a central extension or
establish the upper comparison.
