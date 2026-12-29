# Identifying the sites of a critical expansion

`CriticalIdentificationStatement` implies `CriticalDomain.Expansions`
from `CriticalDomain.Identified` at a fixed degree. This is a derived
specialization of `SiteAwayStatement` and `CriticalChosenStatement` to
the expansion of `CriticalExpansionStatement`. For the distinction
between the multiblock and paired cases see Arthur, *The Endoscopic
Classification of Representations*, §6.4, pp. 330–332 and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, arXiv:1206.0882v5, §7.4, pp. 201–204.

The same hypotheses on membership, assembly, finite and spectral tests,
matching degrees and smaller conclusions govern both predicates on a
domain. Each `CriticalRow.Identified` keeps the comparison and ordinary
spectra of `CriticalRow.Expansion`. In particular the formula induction,
separation, parameter data, realization and twisted comparison inputs
are still required. After specializing to the assembled parameter it uses
the following conditions to control contributions from other sites.

* `SiteParity.Data` distinguishes the simple sites by their determinant
  character and target parity. At the distinguished site the target is
  the target of the local blocks and the character is the determinant
  of the assembled parameter.
* The lower ranks satisfy `Below`. At every other site,
  `SiteDetection.Sources` controls the ordinary inducing data at every
  level, the proper products on symmetric tests, and the support of a
  nonzero predicted distribution.
* In the regular case with at least two blocks, a detected second site
  with the properties of `SiteParity.Second` admits component forms,
  determinants for the receiving signs, lower general linear factors
  with matching Levi descents, and an ordinary regrouping.
* `Branches` is required for the chosen tests. This retains the
  selected ordinary regroupings and all local conditions. Each member
  of the selected pair has the character of the distinguished site.

The predictions are the same in the sources, the twisted calculation
and all the regroupings. The result supplies the tests on the complement
of the selected sites. It does not assert existence of the inducing
data, proper descents, selected regroupings or covering globalizations.
