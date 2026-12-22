# The normalized Picard group at the universe of the component stabilizer

Source: Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §4.8, pp. 68–69: Corollary 4.8.1,
Proposition 4.8.2(2) with its proof, and Lemma 4.8.4.

The definitions of `FiniteEtaleSections` and `NormalizedPicardPremise` are in
[The Picard group of the normalized fixed torus](NormalizedPicard.md).
The latter is a hypothesis, not a theorem. In `NormalizedProperNeutralStatement`
the group in that hypothesis lies in `Type (max u w)`. Here its universe also
accounts for the index type `Λ : Type e` of the root datum.

## Application to the marked component

`NormalizedProperNeutralAtStabilizerStatement` asserts that `NormalizedPicardPremise`
implies the conclusion for the normalized fixed torus of `ComponentFixedNorm`.
The premise is used at the universe levels `u, d, u, max e u w`; the last is
the universe of the stabilizer `L.2`, a subgroup of the semidirect product of
the Weyl group of the root datum with the outer group. The data are
as follows.

* `A : SplitComponent X π F α hπ a t r L` is the marked component of the split
  cameral cover over a geometric point \(s\) of the base. \(X\) is smooth of
  relative dimension one, proper and geometrically connected over the base.
* \(Y\) is `Over.mk (projection X (Over.mk s))`, the fibre curve over \(k\).
* `E : UnitRestriction A.projection.left J`, `U : PowerCoordinates J K I`,
  a basis \(b\) of the cocharacters and `Q : PowerCoordinates K V L.2` are
  given, with \(J\) and \(V\) affine and smooth.
* \(J^\flat\) is `Q.fixedGroup (A.fixedAction δ E U b)`. Here
  `SplitComponent.fixedAction` lets the stabilizer `L.2` of the component act
  on \(K\) through deck transformations and its Weyl matrices on cocharacters.

Assume that the projection of the component satisfies `CurveProperties` over
the fibre curve, that the order of `L.2` is a unit in \(k\), and that
`FiniteEtaleSections Y J♭` holds. Then there is an
`UnframedPicardRepresentation Y J♭` with `ProperNeutralPicard`. The statement
does not assume the remaining hypotheses of the premise. \(Y\) inherits the
curve properties from \(X\) by base change. \(J^\flat\) is affine and smooth
because it is the fixed group of an action of a group of order invertible in
\(k\) on the smooth affine group \(K\).
