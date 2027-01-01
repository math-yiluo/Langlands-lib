# Sums of orbital forms and matching images

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1, pp. 491–492, generate the distribution space on a
quasi-split inner triplet by
\[
 D_{\rm orb}(\widetilde G(\mathbb R))+
 \sum_{G'\in\mathcal E(\widetilde G),\,G'\ne G}
 {\rm transfert}\bigl(D^{\rm st}_{\rm tr\text{-}orb}(G')\bigr).
\]
The other triplets and the \(K\)-triplets on p. 492 use all elliptic
relevant representatives. `realOrbitalSum` isolates the algebraic sum
operation for a single real chart. Its argument \(F\) is any set of
subspaces of the continuous invariant dual. The formula in Lean is
\(D_{\rm orb}+\sum_{M\in F}M\), with finite sums of vectors even for
infinite \(F\). The choice of the actual endoscopic family and its
identification with matching images are separate from this operation.

`realOrbital` uses compact smooth tests, the character and regular
orbital measures of `SourceData`, and neutral stabilizers with their
quotient measures for its generators. It consists of continuous forms
on the invariant quotient whose pullbacks belong to the orbital span.
The Endoscopy premise `Transfer.Archimedean.OrbitalStatement` concerns
the regular integrals. `RealOrbitalIntegrable` imposes absolute convergence
for the neutral stabilizers also at singular points.

## The subspace properties

The argument for V.2.1 (6)–(8), pp. 496–497, uses central translation
and multiplication by characters to isolate components over derived
cosets. In an inner chart with derived subgroup \(d\), write \(N\) for
its image on real points. `RealFibreConditions` requires

* \(M\subset D_{\rm geom}\),
* invariance under the transpose of \(f(x)\mapsto f(zx)\) for every
  central \(z\),
* \(M\subseteq\sum_x(M\cap E_x)\), where `characterFibre` defines
  \(E_x\) by the eigenvalues \(\chi(x)\) for normalized smooth invariant
  characters constant on left \(N\)-cosets.

`RealOrbitalSumStatement` says that the three properties pass from all
members of \(F\) to the orbital sum. They imply invariance under every
geometric character multiplier. Within such a space, a subspace invariant
under all central translations has the three properties exactly when
it is invariant under those multipliers. This follows from inheritance
of the finite expansion of each individual pairing and the criterion
in `RealCharacterExtensionStatement`. The multiplier assertion concerns
the derived-coset characters used for (6).

## The matching step

For any norm chart and coefficients \(b\), consider `realMatchingImage`
of an auxiliary space having the three properties. This construction
uses the stable geometric part upstairs, with its auxiliary character
and the raw regular orbital equations of `Matches`. The coefficients
use the discriminant ratio of `rawFactor`. The source image has the three
properties in either of the following cases.

* The measures are compatible and there are no rational matching pairs.
  Then the matching image is zero.
* The matching image of zero is zero, and each central \(z\) has a linked
  auxiliary central \(w\) with aligned stabilizer measures on both sides.
  For any two pairs \(x,r\) and their simultaneous translates \(y,s\)
  by \((w,z)\), require \(b(y)/b(s)=b(x)/b(r)\).

Here `RealMatchingTranslationStatement` supplies translation invariance,
and `RealMatchingSplittingStatement` supplies the splitting under
separation. The implication does not assert the existence of a transfer
or of linked central lifts for any particular endoscopic datum.
