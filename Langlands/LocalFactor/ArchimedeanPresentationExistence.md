# Existence of archimedean Weil block presentations

This module proves that the presentations `ComplexPresentation` and
`RealPresentation` of `Langlands.LocalFactor.ArchimedeanPresentation` exist for
every continuous finite-dimensional complex representation of `ComplexWeil`, or of
`RealWeil`, on which the complex Weil group acts by semisimple endomorphisms. A
presentation consists of a list of blocks and an actual
`FiniteRepresentation.Equiv` from the sum model of the blocks to the given
representation; the module constructs both. The hypotheses are only continuity and
semisimplicity: no presentation, no classification of representations of the Weil
groups and no epsilon identity is assumed.

## Main results

All results are for `FiniteRepresentation.ContinuousObjects.{0, uV}` with an
arbitrary carrier universe `uV`, so they include the carriers in `Type` used by
`ArchimedeanLift.Continuous`.

- `ComplexPresentation.nonempty_of_isSemisimple`: if every
  `V.val.representation z` (`z : ComplexWeil`) is semisimple
  (`Module.End.IsSemisimple`), then `ComplexPresentation V` is nonempty.
  `ComplexPresentation.ofIsSemisimple` is a chosen presentation.
- `RealPresentation.nonempty_of_isSemisimple`: if every
  `V.val.representation (RealWeil.ofComplex z)` is semisimple, then
  `RealPresentation V` is nonempty. `RealPresentation.ofIsSemisimple` is a chosen
  presentation.
- `ComplexPresentation.ofRankZero` and `RealPresentation.ofRankZero`: the
  presentation with the empty block list of a representation of rank zero, with
  intertwiner `zeroEquiv`.
- `FiniteRepresentation.HasRelativelyCompactImage A`: the closure of the image of
  `A.representation` is compact for the usual (module) topology of the
  finite-dimensional space `Module.End ℂ A`. Then
  `isSemisimple_of_hasRelativelyCompactImage` shows that every operator of `A` is
  semisimple, and `ComplexPresentation.nonempty_of_hasRelativelyCompactImage` and
  `RealPresentation.nonempty_of_hasRelativelyCompactImage` give presentations.
- `Endoscopy.Parameter.twistContinuous χ V` is the twist `FiniteRepresentation.twist` of a continuous
  representation by a continuous character `χ : G →ₜ* ℂˣ`, with its continuity
  certificate. `isSemisimple_twist` shows that twisting preserves semisimplicity of
  each operator, so `ComplexPresentation.nonempty_twist` and
  `RealPresentation.nonempty_twist` present the twists of semisimple
  representations, and `ComplexPresentation.nonempty_twist_of_hasRelativelyCompactImage`
  and `RealPresentation.nonempty_twist_of_hasRelativelyCompactImage` present the
  twists of representations with relatively compact image.

## Proof

**Relatively compact image.** `exists_jordanPair_of_not_isSemisimple` shows that an
operator `T` on a finite-dimensional complex space that is not semisimple has a
Jordan pair: `T w = μ w` and `T v = μ v + w` with `w ≠ 0`. Indeed its minimal
polynomial is not squarefree (Mathlib's
`Module.End.isSemisimple_of_squarefree_aeval_eq_zero`), so it is `(X - μ)² r` for
some root `μ` and polynomial `r`. Since `(X - μ) r` has smaller degree, it does not
annihilate `T`, so some `y` has `w = (T - μ) r(T) y ≠ 0`; take `v = r(T) y`.
`isSemisimple_of_bounded` assumes that every matrix coefficient `h ↦ φ(ρ h x)` is
bounded on the group. For a Jordan pair of `ρ g`, the coefficients along `g ^ n`
and `g⁻¹ ^ n` force `|μ| = 1`, and then `μ ρ(gⁿ) v = μⁿ (μ v + n w)` grows linearly
in `n`, a contradiction. `bounded_of_hasRelativelyCompactImage` supplies the bound:
the coefficient is a continuous linear function on `Module.End ℂ A`, hence bounded
on the compact closure of the image.

**Joint eigenvectors and characters.** `exists_joint_eigenvector` gives a common
eigenvector of a commuting family of semisimple operators on a nonzero space, from
the Library theorem `joint_eigenspaces_span`. `exists_eigencharacter` shows that the
eigenvalues along a common eigenvector of a continuous representation form a
continuous character `G →ₜ* ℂˣ`: they are a quotient of matrix coefficients
(`continuous_coefficient`).

**Assembly.** `lineIntertwiner` and `planeIntertwiner` embed a block as the line
through an eigenvector, or as the plane spanned by two vectors. In a semisimple
representation, `exists_complement` finds a subrepresentation complementary to the
image of an injective block intertwiner, and
`FiniteRepresentation.continuousSubrepresentation` makes it a continuous
representation of smaller rank. `sumEquivOfInjective` assembles the block, the
complement and a presentation of the complement into an equivalence from the binary
sum, which is the next step of the sum model.

**Complex case.** By induction on the rank. The group `ComplexWeil` is commutative,
so its operators commute and the representation is semisimple
(`commutingSemisimplicity`). A common eigenvector `v` with eigencharacter `η` spans a
copy of the block `complexCharacterData η`; the complement is presented by
induction.

**Real case.** By strong induction on the rank. The representation is semisimple by
`CommutingSemisimplicityStatement.realWeil commutingSemisimplicity`. Let `v` be a
common eigenvector of the complex Weil group with eigenvalues `χ(z)`, and
`w = ρ(j) v`; then `ρ(z) w = χ(z̄) w` and `ρ(j) w = χ(-1) v`.

- If `χ(z̄) ≠ χ(z)` for some `z`, then `w` and `v` are linearly independent and span
  a copy of the real induction `RealBlock.induced (complexCharacterData η)`, where
  `η` is the eigencharacter of `w`; the intertwiner sends `(a, c)` to `a w + c v`
  and matches `twoDimensionalAction_apply`.
- Otherwise `ρ(j)` preserves the joint eigenspace of `χ`, and an eigenvector `u` of
  `ρ(j)` there is a common eigenvector of the whole real Weil group. Its continuous
  eigencharacter factors through `RealWeil.abelianCoordinate` by
  `RealWeil.abelianization`, giving a character `ξ : ℝˣ →ₜ* ℂˣ` and the block
  `RealBlock.character (realCharacterData ξ)`.

In both cases the complement is presented by induction.

## Provenance

The statements are derived. The block types are those of the classification of
irreducible representations of the archimedean Weil groups, J. Tate, *Number
theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), (2.2.2),
printed p. 10: quasi-characters for both fields and, for the real field, inductions
of quasi-characters of `ℂˣ`. This module does not use that classification; it proves
the decomposition directly from semisimplicity, as described above. The criterion
that relatively compact image implies semisimplicity is proved here by the
elementary Jordan-pair growth argument above rather than by averaging over a
compact group.
