# The maximal norm in geometric coordinates

`Langlands.Stabilization.Descent.ParticularLiftComparisonStatement` is a
geometric criterion for the input `ParticularLift.Comparison` to the
central lift calculation. This file states the criterion. The conventions
come from Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.6.2 (4), p. 381, and vol. 2, VII.1.7 (1),
pp. 763–764. The compatible charts and the implication between Library
structures are internal formulations.

## Identification of the tori

Write \(T\) for the parent's torus and \(T_\theta\) for its coinvariants.
`ConormChart` identifies \(T_\theta\) with the geometric torus \(S\) of the
endoscopic group. It records the isomorphism \(e\) over the algebraic
closure and the induced multiplicative equivalence \(w\) on points.
`Realizes` compares a set of root and coroot pairs on \(T_\theta\) with
the actual pairs for a torus map \(i\) into a connected reductive group.
A pair \((\alpha,\lambda)\) goes to
\((\alpha\circ e^{-1}, e\circ\lambda)\). This is the transport convention
of `TwistedElliptic.WeylComparisonStatement`.

The first clause gives an endoscopic realization and the identity chart
for any dual point of the torus of a frame. Here the torus of the
realization is literally \(T_\theta\). This is the direct specialization
of `TwistedElliptic.endoscopicRoots` and `TwistedElliptic.endoscopicSpace`
using the geometric properties in the frame.

## The chosen coordinate systems

`ParticularLift.Framed X C` retains a quasi-split chart, a frame and a
twisted inner form of the actual twist of `X`. It identifies the supplied
coordinates `C` by equality with `PrenormParameters.Model.coords`.
`read` and `write` use that equality in the two directions.

For a parent `A` and child `D`, `Aligned A D f` requires the following
data at the given change \(f\).

* A chart as above realizes `A.frame.T.endoPairs 1` on the child's
  maximal torus. The character \(1\) corresponds to the pinned maximal
  element. The child's torus twist is the identity.
* A central element \(z\) of the child accounts for the choice of
  origin. In the two model coordinates the torus function of \(f\)
  sends the child conorm of \(w(x)z\) to \(x\) for **all**
  \(x\in T_\theta\). This is the inverse direction of the map of
  contracted products in VII.1.7.

These conditions specify the realization of the change at the chosen
representative. The first clause alone does not identify an independently
supplied child or determine the torus function of a `System.Parameters`.

The second clause recovers `Nonempty (Comparison f)` for these same
coordinates. The geometric map on tori is the parent conorm followed by
\(w\). The centre condition comes from the root kernel criterion and the
fact that every endoscopic root is trivial at the conorm of a central
point, as expressed by `EndoscopicSpaceReduction.endoPair_value`. The two origins
are represented by \(1\) and \(z\) in the quotients of centres.

For the reflection condition, each parent orbit root outside type 3
contributes its `endoPair` at the trivial dual character. The corresponding
absolute child root has period one and neither doubling condition since
the torus twist is trivial. The formula for `EndoscopicTorus.Reflects`
uses the composite of the character and cocharacter, so the two
reflections agree after transport to \(T_\theta\). The change intertwines
Weyl actions and a central translation is fixed by the child Weyl group.
This explains how the statement recovers the reflection equation for
`f.weyl` from geometric root data without assuming surjectivity of that
map or the existence of a lifted pair.
