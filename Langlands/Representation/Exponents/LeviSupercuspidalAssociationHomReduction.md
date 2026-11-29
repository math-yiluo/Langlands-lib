# Association gives a nonzero intertwiner (Renard VI.5.4, (i) ⇒ (ii))

This module derives `LeviSupercuspidalAssociationHomStatement`, the
implication (i) ⇒ (ii) of the Theorem of Renard VI.5.4 for actual represented
parabolics, from the Jacquet filtration and a same-Levi normalizer property.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, proof of VI.5.4, (i) ⇒ (ii), printed p.174 /
PDF p.180, with VI.5.3 (iii) (printed p.173 / PDF p.179) and Lemma VI.3.6
(printed pp.147–148 / PDF pp.153–154). The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## The same-Levi normalizer statement

`RepresentedSameLeviNormalizerStatement` applies over every field `k` to a
connected reductive `G` and two actual rational parabolics `p : P ⟶ G`,
`p' : P' ⟶ G` with rational Levis `l : M ⟶ P`, `l' : M ⟶ P'` and the same
Levi embedding `l' ≫ p' = l ≫ p`. Suppose `a ∈ P(k)`, `b ∈ P'(k)` and
conjugation by `a * b` restricts to an automorphism `σ` of `M`, expressed as
`σ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso (a * b)).hom`. Then `a * b ∈ M(k)`.
In the notation for parabolics of Renard V.4, this is the inclusion
`P(k) P'(k) ∩ N_G(M)(k) ⊆ M(k)` for `P, P' ∈ P(M)`.
`RepresentedSameLeviNormalizerProof` proves the property using dynamic
parabolics.

VI.5.3 (iii) uses a chosen representative `z i` in each double coset.
The normalizer property compares this representative with `g⁻¹` in the
double coset of the inverse associating point.

## Coefficient lemmas

- `rationalPoints_map_comp_innerIso` computes the point map of `j ≫ Int(z)` as
  `y ↦ z * j(y) * z⁻¹` using `rationalPoints_map_innerIso`.
- `inv_comp_eq_comp_innerIso_inv` turns an association equation for `φ` at `g`
  into one for `φ⁻¹` at `g⁻¹` using the composition law for inner automorphisms.
- `rationalPoints_map_injective_of_isClosedSubgroup` gives injectivity of the
  point maps of closed subgroup inclusions.
- `normalizer_point_identity` takes conjugations `ψ : M' ≅ M` by `z` and
  `φ : M ≅ M'` by `g`. If `z * g` is the image of `m ∈ M(k)`, then
  `m⁻¹ ψ(y) = φ⁻¹(y) m⁻¹` for `y ∈ M'(k)` by injectivity of the point map of
  `M` and a group computation.
- `normalizerCoefficientEquiv` uses that identity to show that
  `v ↦ T (ρ(m⁻¹) v)` is an equivariant linear equivalence from `ρ ∘ ψ` to
  `ρ'`, where `T : ρ ≃ₗ[ℂ] ρ'` is the association equivalence.

## Main theorem

`leviSupercuspidalAssociationHom_of_inputs` proves the statement from
`LeviJacquetInductionSupercuspidalFiltrationStatement.{u, v}` (VI.5.3 (iii))
and `RepresentedSameLeviNormalizerStatement.{u}`.

1. Association `φ : M ≅ M'` at `g` makes `M` and `M'` conjugate. VI.5.3 (iii)
   gives the enumeration `c`, representatives `z`, conjugations `φz i : M' ≅ M`
   and a filtration `s` of `r_{P'} i_P ρ` whose `i`th grade is equivalent to
   `ρ` pulled back by `φz i`.
2. The double coset of `g⁻¹` contains an element conjugating `M'` onto `M`
   via `φ⁻¹`, so it is `c j` for some `j`. `DoubleCoset.eq` writes
   `z j = a * g⁻¹ * b` with `a ∈ P(k)` and `b ∈ P'(k)`.
3. The parabolic `p' ≫ Int(g⁻¹)` with Levi map `φ.hom ≫ l'` has Levi embedding
   `l ≫ p` by `IsRationalLeviSubgroup.iso_comp` and `IsParabolicSubgroup.comp_iso`.
   The point `a * (g⁻¹ b g) = z j * g` normalizes `M` with automorphism
   `φ ≪≫ φz j`. The normalizer property gives `m ∈ M(k)` with image `z j * g`.
4. `normalizerCoefficientEquiv` identifies the `j`th grade with `ρ'`.
5. `rationalPointsJacquetCartanDatum_of` constructs the Jacquet–Cartan datum
   on the inducing Levi from `jointSpecialCompactBasisExistence`,
   `standardCocharacter` and `standardParabolicOrder`.
   `rationalPointsIrreducibleAdmissible_of_jacquetCartanDatum` then gives
   admissibility of `ρ`. The grades are equivalent to pullbacks of `ρ` along
   topological group isomorphisms, so they are admissible by
   `isAdmissible_comp_continuousMulEquiv` and `isAdmissible_of_equiv`.
   `isAdmissible_of_objectRepFiltration` gives admissibility of `r_{P'} i_P ρ`.
6. `exists_nonzeroIntertwiner_to_leviInduction_of_graded_equiv` realizes the
   grade as a quotient of `r_{P'} i_P ρ` using its compact norm-kernel
   restriction. Its equivalence to `ρ'` and Frobenius reciprocity give a
   nonzero intertwiner `i_P ρ → i_{P'} ρ'`.

The universes, topologies and written-out supercuspidality and association
conditions are those of the implication statement.
