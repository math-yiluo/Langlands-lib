# Resolution of a normal surface with analytically normal singularities

The theorem `Langlands.AlgebraicGeometry.normalSurfaceResolution` proves
`Langlands.AlgebraicGeometry.NormalSurfaceResolutionStatement`. Let `X` be a normal integral
Noetherian scheme of dimension at most two. Suppose its singular points form a finite set and
the maximal-ideal completion of the local ring at each singular point is normal. Then an
integral regular scheme admits a proper birational morphism to `X`.

## The argument

The proof splits the dimension bound `topologicalKrullDim X ≤ 2` into dimension at most one
and dimension exactly two.

**Dimension at most one.** The lemma `exists_resolution_of_topologicalKrullDim_le_one`
resolves `X` by its identity morphism. Every stalk of `X` is a normal domain, so
`IsRegular.of_isIntegrallyClosed_stalk` gives regularity at this dimension bound. The
commutative algebra behind it is the characterization of discrete valuation rings. The identity
is proper and is birational because it induces identities on the generic points and their
stalks. [Stacks, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)

**Dimension two.** Here the proof uses Lipman's theorem in the form
`AlgebraicGeometry.tfae_exists_isAlteration_isRegular`. Its condition (4) says the
normalization `X^ν → X` is finite, `X^ν` has finitely many singular points, and the completion
of its local ring at each of them is normal. Condition (2) says `X` has a resolution of
singularities. The proof obtains the implication from (4) to (2) with `List.TFAE.out 4 2`.
[Stacks, Tag 0BGP](https://stacks.math.columbia.edu/tag/0BGP)

The proof uses `finite_irreducibleComponents_of_isCompact` to supply the compact-open finiteness
condition for constructing the normalization `Scheme.stacksNormalization` with source
`Scheme.normalizationScheme`. The lemma `isIso_stacksNormalization_of_isNormal` applies
`Scheme.isIso_normalization_restrict_of_isNormal` to the whole of `X` and uses locality on the
target to show that the normalization is an isomorphism.

The lemma `normalizationScheme_lipmanCondition_of_isNormal` derives finiteness of the
normalization morphism from this isomorphism. Its injective point map sends singular points to
singular points, since regularity of the image stalk would imply regularity of the source stalk.
Thus the singular set of the normalization lies in the preimage of a finite set under an
injection. The lemma defines the singular set as the complement of the locus of points with
regular local ring, which agrees definitionally with the singular locus in Lipman's theorem.

A stalk isomorphism takes the maximal ideal and its powers to the corresponding ideals of the
other stalk. The induced quotient isomorphisms commute with the transition maps, so
`FormallySmoothLocalCompletion.adicCompletionAlgEquiv` assembles them into an isomorphism of
completions. This transfers normality of the completions from `X` to its normalization.

## Regularity of the resolving scheme

Condition (2) gives `IsResolution r` for a morphism `r` from `Y` to `X`. The modification
part of `IsResolution r` supplies `IsBirational r ∧ IsProper r ∧ IsIntegral Y`. The
birationality predicate is the one used in `NormalSurfaceResolutionStatement`. The
regularity part, `StacksIsRegular Y`, gives an affine neighbourhood of every point with regular
ring of sections.
[Stacks, Tag 0AAZ](https://stacks.math.columbia.edu/tag/0AAZ),
[Tag 0BGK](https://stacks.math.columbia.edu/tag/0BGK), and
[Tag 02IS](https://stacks.math.columbia.edu/tag/02IS)

The lemma `isRegular_of_exists_affineOpens_isRegularRing` proves stalkwise regularity, the
property expressed by the statement's `IsRegular Y`. For a point `y` and an affine
neighbourhood `U` with regular ring of sections, the stalk is isomorphic to the localization
of `Γ(Y, U)` at the prime corresponding to `y`. `IsRegularRing` makes that localization a
regular local ring, and the isomorphism transports the property to the stalk.

## Sources

- Stacks Project, Chapter *Resolution of Surfaces* (Tag 0ADW), Theorem 14.5, Tag 0BGP
  (Lipman), as in the chapter at version `ed88ff78`. The Stacks Project in turn cites
  J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207, Theorem on page 151.
- The Lean proof of Tag 0BGP is that of the Stacks copy (AxiomMath/Stacks, commit
  `c496df0d9beea9deaeabcea8492605f9a0a2313b`, Apache-2.0), file
  `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/LipmanTheorem.lean`. The
  normalization morphism named `Scheme.normalization` in that source is
  `Scheme.stacksNormalization` in the Library, and its regularity predicate `IsRegular` is
  `StacksIsRegular` (`licenses/Stacks/STX-RENAMES.tsv.md`).

## Place in the Library

This file imports the Stacks copy directly, so it is a bridge file in the sense of
`notes/library/roots-and-import-rule.md`. Other Library files that need the theorem import
this file, not the copy.
