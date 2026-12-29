# Orbital distributions in the real invariant dual

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.2.1 (7)–(8), pp. 496–497, start the induction on transferred
orbital distributions with central translation and character multiplication
on ordinary orbital distributions. Here the real chart has twist \(\alpha\),
source character and regular orbital measures from `SourceData`, and
neutral stabilizers `realNeutral C` from the scheme centralizers at **all**
points. `realNeutral_le` is the inclusion in the full rational stabilizer
from `schemeCentralizer`. `RealOrbitalIntegrable` requires absolute
convergence on manifold tests for every such datum. It concerns also
singular points, independently of the regular orbital theorem used in
`realArchOrbital`.

Write \(A\) for `realArchOrbital`, \(W\) for `realGeom`, and \(O_t\) for
`realOrbitForm`, the neutral orbital integral in `OrbitalPairing` with
its datum's quotient measure. The map `orbitalPull` composes continuous
forms with the projection to the invariant quotient and forgets continuity.
`realOrbital` is the inverse image \(M\) of the linear span of the \(O_t\)
under this map. All spaces use the same source measure frame.

`RealOrbitalActionsStatement` asserts the following facts.

* Pullback is injective. It maps \(M\) onto the full orbital span precisely
  when each \(O_t\) is continuous for the raw test topology and vanishes
  on the common kernel of the regular orbital evaluations. This criterion
  keeps the analytic descent question explicit.
* \(M\le W\) and \(M\) is closed under the normalized smooth invariant
  characters of `ClosedUnderAffineCharacters`. In fact for each smooth
  twisted-conjugation invariant function \(m\) and \(\delta\in M\) there
  is a unique form in \(M\) with pullback \(f\mapsto\delta([mf])\).
  This includes scalar multiples of the normalized characters.
* When the pullback of \(\varepsilon\) is
  \(f\mapsto\delta([x\mapsto f(zx)])\) for a central real point \(z\),
  membership in \(M\) is equivalent for the two forms. The quotient
  operator giving this action is specified in `RealCentralTranslation`.

The first assertion uses the quotient topology. The other assertions use
the action on the actual generators, by scalar multiplication for an
invariant multiplier and by transport of the neutral measure for a central
translation. These are the orbital cases of (7)–(8).
