# The normalized Picard interface under the fixed torus condition

Source: Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §4.8, pp. 68–69: Corollary 4.8.1,
Proposition 4.8.2(2) with its proof, the Galois description of \(J^\flat_a\)
and Lemma 4.8.4.

In Lemma 4.8.4 Ngô assumes that the fixed torus \(T^{W_{\tilde a}}\) of the
stabilizer of the marked cameral component is finite and unramified over the
geometric field \(k\). From this he deduces that the automorphisms of the
Picard stack of \(J^\flat\) form a finite étale group, so that the stack is
Deligne–Mumford. This module states the result for the unframed Picard group
under that condition itself. The condition replaces the hypothesis that the
sections of \(J^\flat\) form a finite étale group scheme.

## Data

The data are those of `NormalizedProperNeutralAtStabilizerStatement` in
[The normalized Picard group at the universe of the component stabilizer](NormalizedPicardStabilizer.md).

* `A : SplitComponent X π F α hπ a t r L` is the marked component of the split
  cameral cover over a geometric point \(s\) of the base, with \(k\)
  algebraically closed. \(X\) is smooth of relative dimension one, proper and
  geometrically connected over the base.
* \(Y\) is `Over.mk (Hitchin.projection X (Over.mk s))`, the fibre curve
  over \(k\).
* `E : UnitRestriction A.projection.left J`, `U : PowerCoordinates J K I`,
  a basis \(b\) of the cocharacter lattice and `Q : PowerCoordinates K V L.2`
  are given, with \(J\) and \(V\) affine and smooth.
* \(J^\flat\) is `Q.fixedGroup (A.fixedAction δ E U b)`.
* \(\rho\) is `(cameralRepresentation δ).comp L.2.subtype`, the action of the
  stabilizer `L.2` on the cocharacter lattice. `fixedTorus k b ρ`, from
  [Sections of the normalized fixed torus](FixedTorusSections.md), is the
  fixed group of the action of `L.2` on \(\mathbb{G}_m^I\) over \(k\) through
  the matrices of \(\rho\) in the basis \(b\). It is Ngô's
  \(T^{W_{\tilde a}}\).

## Statement

`NormalizedPicardInterfaceStatement` assumes `NormalizedPicardPremise` at
the universe levels `u, d, u, max e u w`, as in
`NormalizedProperNeutralAtStabilizerStatement`. It also assumes the following:

* `fixedTorus k b ρ` is finite (`IsFinite`) and formally unramified
  (`FormallyUnramified`) over \(k\);
* the projection of the component satisfies `CurveProperties` over the fibre
  curve;
* the order of `L.2` is a unit in \(k\).

Under these assumptions it asserts two things:

* `HasLocallyConstantSections Y J♭`: fppf locally on the test scheme, every
  section of \(J^\flat\) on a family of the curve is pulled back from a
  section over \(k\);
* there is an `UnframedPicardRepresentation Y J♭` with `ProperNeutralPicard`.

The premise is a hypothesis of the statement, not a theorem of the Library.

## The reduction

`normalizedPicardInterface` proves that `LocallyConstantSectionsStatement`
(from [LocallyConstantSections](LocallyConstantSections.md)) and
`NormalizedProperNeutralAtStabilizerStatement` together imply
`NormalizedPicardInterfaceStatement`.

The proof uses `SplitComponent.fixedGroup_finiteEtaleSections` from
[Sections of the normalized fixed torus](FixedTorusSections.md). That theorem
turns the finite and unramified fixed torus, together with the curve
properties, into `FiniteEtaleSections Y J♭`. Feeding this into
`LocallyConstantSectionsStatement` gives the first conclusion. Feeding it,
with the premise and the invertibility of the order of `L.2`, into
`NormalizedProperNeutralAtStabilizerStatement` gives the second.
