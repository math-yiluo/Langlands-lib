# Simultaneous geometric coefficient problems

The recursion in Arthur, *A stable trace formula I. General expansions*,
§7, pp. 90–95, passes from the ambient group to each chosen auxiliary
extension for a proper elliptic endoscopic datum. `CoefficientSystem`
records the inputs to this recursion for a collection of groups over
one number field.

Each `GeometricSetting` fixes the group, central torus, character, places,
tests and bases of actual distributions. The invariant coefficients are
given in the invariant basis for every semisimple part. For each setting
the system specifies the proper representatives and auxiliary transfers.
The collection contains the setting on each of these auxiliary groups
at the same places. Existence and arithmetic properties of the choices,
including the unramified condition of Lemma 7.1, belong to the global
auxiliary data used to instantiate a system.

`Inputs` requires locally finite support of invariant coefficients, the
admissible elliptic support condition on the elliptic input, and the
bounded preimage property of the transfers.

The unknown `Lower` consists of the lower coefficients for the two ranges,
the lower elliptic subset, and a finiteness proof for every target part.
`families` supplies the data of (7.1)–(7.4) at that setting. `IsSolution`
requires the lower coefficients and lower elliptic subsets to be obtained
from those very families at the auxiliary settings, by the rule `Uses`.
It restricts to stable indices for the next step. The residual at the
current step is still computed on the extended basis.

`Supported` states the elliptic input and summability conditions for the
assembled families and local finiteness of the parts carrying nonzero
residual coordinates. It imposes no global coefficient comparison or
vanishing off the stable basis.
