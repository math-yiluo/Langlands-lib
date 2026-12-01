# Normal semistable models of pointed curves of genus zero

`Langlands.AbelianScheme.PointedGenusZeroSemistableModelStatement` is the
genus zero case of semistable reduction (Stacks Project, *Semistable
Reduction*, Section 15): a smooth proper geometrically connected curve of
genus zero over the fraction field of a discrete valuation ring, with a
rational point, is the generic fibre of a normal semistable curve over the
discrete valuation ring. The module states the proposition and does not
prove it.

## Statement

For every universe `u`, every discrete valuation ring `R : Type u`
(`IsDomain R`, `IsDiscreteValuationRing R`) with fraction field `K : Type u`
(`IsFractionRing R K`), every scheme `C : Scheme.{u}` and every morphism
`c : C ⟶ Spec K` such that

1. `IsSmoothProperCurve c` (from `Langlands/AbelianScheme/CurveAlbanese.lean`:
   `c` is smooth of relative dimension one, proper and geometrically
   connected),
2. `c.genus = 0`, and
3. `C` has a `K`-rational point: a morphism `s : Spec K ⟶ C` with
   `s ≫ c = 𝟙`,

there are a scheme `X : Scheme.{u}` and morphisms `x : X ⟶ Spec R`,
`i : C ⟶ X` such that

- `IsSemistableCurve x` (from `Langlands/AbelianScheme/SemistableCurve.lean`):
  `x` is proper and flat, and its fibre over the geometric point given by an
  algebraic closure of the residue field of each point of `Spec R` is a
  reduced, connected, one-dimensional curve each of whose points is a smooth
  point or an ordinary double point;
- `Langlands.AlgebraicGeometry.HasNormalStalks X`: every stalk of `X` is an
  integrally closed domain;
- `IsPullback i c x (Spec.algebraMap R K)`: `i` identifies `C` with the
  generic fibre of `X`.

The genus is `AlgebraicGeometry.Scheme.Hom.genus` of the weil-conjectures
package, the `K`-dimension of the space of global differential forms
`Γ(C, Ω¹_{C/K})`. For a smooth proper curve it equals the arithmetic genus
`dim_K H¹(C, 𝒪_C)` (`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`),
which is the genus of the Stacks Project.

## Relation to the sources

Source: the Stacks Project, version ed88ff78 (printed page numbers equal PDF
page numbers), chapter *Semistable Reduction* (tag 0C2P), registered as
`stacks-project-ed88ff78-semistable-reduction`, Section 15 (tag 0CDK, printed
pp. 54–55), the paragraph after the reduction step: if `R` is a discrete
valuation ring with fraction field `K` and `C` is a smooth projective curve
over `K` with `H⁰(C, 𝒪_C) = K`, of genus zero and with a `K`-rational point,
then `C ≅ P¹_K`, and `P¹_R` is a model of `C`, so `C` has good and semistable
reduction. The isomorphism `C ≅ P¹_K` is the characterization of the
projective line in the chapter *Algebraic Curves* (tag 0BRV, registered as
`stacks-project-ed88ff78-algebraic-curves`), Proposition 10.4 (tag 0C6U,
printed p. 20), condition (6): `H⁰(C, 𝒪_C) = K`, genus zero, and an
invertible module of degree one, here `𝒪_C(p)` for the rational point `p`.

The Lean statement follows:

- Hypotheses. A smooth proper curve over a field is projective, and
  `H⁰(C, 𝒪_C) = K` because `C` is proper, geometrically reduced and
  geometrically connected over `K`. The genus conditions agree by
  `AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`.
- Conclusion. Take `X = P¹_R`, `x` its structure morphism and `i` the
  isomorphism `C ≅ P¹_K` followed by the inclusion of the generic fibre
  `P¹_K = P¹_R ×_{Spec R} Spec K`; the square is a pullback. `P¹_R` is proper
  and smooth over `R`, hence flat. It is regular, being smooth over the
  regular ring `R`, so its local rings are regular local rings, hence
  integrally closed domains. Its geometric fibres are projective lines over
  algebraically closed fields: reduced, connected and one-dimensional, with
  every local ring formally smooth over the field. These are the conditions
  of `IsSemistableCurve`.

In positive genus semistable reduction goes through minimal models
(Sections 16 and 17 of *Semistable Reduction*), which are then unique
(Lemma 10.1, tag 0C6B, printed p. 39). In genus zero the Stacks Project
treats minimal models separately (proof of Lemma 14.5, tag 0CDG, printed
pp. 53–54, through Lemma 12.4, tag 0CDA, printed p. 47); the explicit model
`P¹_R` avoids them.
