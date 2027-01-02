# Choosing a comparison at each parameter

`SiteIdentitiesStatement` gives the shorter family identities used by
`RemainingSites` on one spectral expansion. This is a derived step in the
support argument for Arthur, *The Endoscopic Classification of
Representations*, Theorem 1.5.2, and Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, Theorem 2.5.2.

Fix the twisted comparison and the spectral expansion, the simple sites
and their spectra, and the embeddings and targets of `DiscreteRange`.
Assume `AtParameters` and support below the standard degree. At $ψ$ the
omitted set consists exactly of the simple sites for which the source
has `Absent ψ`. Product sites are retained.

`SiteComparisons` imposes the following requirements.

* `SingleTargets` requires each fixed block of full degree to come from
  a block at some simple site, with the target parity. For a prescribed
  determinant the block must have a representative with central character
  whose power by the Arthur length equals that determinant.
* When some site is omitted and some site is admissible, one admissible
  site must have `CompanionInputs`. These include the relevant comparison
  data for the second site when the family has a pair of simple sites.
* When some site is omitted, none is admissible and the number of blocks
  differs from one, require `RetainedExpansion` for this omitted set. This
  includes the regular and elliptic regroupings and their common values.

Given `CompanionSupportStatement`, its three supplementary comparison
premises and `TwistedOmissionStatement`, the conclusion says that a
one-block parameter admits a presentation at some site, and that
`RemainingForms` holds at **every** parameter for the indicated omitted
set. The statement supplies neither the block realizations nor the
comparison data. It makes no deduction of individual vanishing from an
identity of sums.
