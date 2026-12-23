# Sums of transferred distributions and compact support

`Weighted.EndoscopicQuotientStatement` concerns Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.3.9, p. 969,
formula (1) and the definition following it. It also gives the reduction to
one transferred distribution used in VIII.4.1, p. 970. Use compatible measure
coordinates throughout.

Let $E_i$ be the effective elliptic data on the Levi with transfer maps on
ordinary test classes. The subspace $U_i$ specifies the allowed stable
distributions, in the application geometric distributions with strongly
regular support. `leviTransferSum E U` is the sum of the transposes of these
maps on the $U_i$. Its range is the domain considered here. The application
uses the transfer presentation of the geometric space on this range.

Take $I_i$ to be the individual forms of `EndoscopicFamily.compactIntegral`
or, for the distinguished datum, `EndoscopicFamily.principalIntegral`. The
argument applies to any such family of linear forms with the indicated
descent and invariance data. The representative of the compact endoscopic
integral on the full dual is `Weighted.endoscopicIntegral E U I` from the
construction of II.1.15. Its values outside the transfer range play no role.

* `PresentationStatement` takes `WeightedQuotientLaws` of II.1.15 as input
  through the first implication. It assumes the kernel presentation by
  `weightedRelations`, vanishing on irrelevant inductions and a common
  descent sum on all placements of each relevant datum. Automorphisms may
  permute the weighted terms of the latter sum. These are the uses of the
  analogues of II.1.13–14. The conclusion is `Computes`, the evaluation
  formula on every lift, and independence of the chosen decomposition.
* `SingleTransferStatement` characterizes identities with a linear form of
  the distribution, at a fixed test. It suffices to check each transferred
  distribution separately against its individual form. This includes
  comparison of the descended compact form to the ordinary one.
* `SupportTransferStatement` assumes a presentation for each distribution
  under consideration in which each stable support point corresponds to an
  ordinary support point. It also assumes that the ordinary correspondents
  of a compact set modulo the stable action lie in a compact set modulo the
  ordinary action. These are geometric hypotheses on matching, with no form
  values in them. Under these hypotheses the individual compact support
  property VIII.1.9(2) passes to the descended distribution. Existence of a
  single such presentation for each input suffices.
