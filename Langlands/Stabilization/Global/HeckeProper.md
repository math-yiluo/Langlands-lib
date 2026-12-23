# Proper endoscopic terms on connected Hecke spaces

`HeckeProperStatement` expresses the subtraction in Arthur,
*The Endoscopic Classification of Representations*, §3.2, pp. 134–135,
using `Ordinary.Spectral.DiscreteInduction.Diagram` and the component
extension of `HeckeComponent`. The ordinary diagram supplies the discrete
traces, recursive differences, global elliptic classes, auxiliary
extensions, transfers and coefficients.

## Inputs

`HeckeDiagram` adds one connected presentation at each site, Hecke
matching for every proper class, a finite list of active classes at each
level and the level expansions of the traces. Proper means all classes
except the principal one at a quasisplit site. In particular the
principal datum stays in the sum at a nonquasisplit site.

* The trace formula input `trace` gives the level eigenexpansion.
* The ordinary stabilization inputs `null` and `stable` give vanishing
  of the auxiliary stable forms on the projected transfer kernels and
  stability of the quasisplit differences on the indicated orbital
  evaluations. `Comparison` asks for vanishing of `differenceAt` on
  refinements above one extra finite set. Only the nonquasisplit
  conclusion uses this last hypothesis.
* The transfer and spherical algebra inputs are `admissible`, `spherical`
  and `realizes`. The last requires a common finite realization of a
  matching pair after projection, with `Endoscopy.Global.IsTransferAt`
  for the actual transfer datum. `normalized` takes the radius shift to
  be zero, corresponding to compatible infinitesimal coordinates as in
  Arthur §3.2, p. 132.

## Conclusions at each nonnegative radius

The proper transferred value is the auxiliary recursive difference on
any matching test. It vanishes for inactive classes. Thus the component
trace minus the component difference has the finite sum expression
`Total` with coefficients `Setting.iota` at every admissible level.
For quasisplit sites the component difference admits `StableReduction`,
the inductive presentation used to obtain a stable Hecke expansion.
Every proper target admits the same reduction. At a nonquasisplit site
the ordinary comparison gives zero difference, so the proper sum alone
computes the trace.
