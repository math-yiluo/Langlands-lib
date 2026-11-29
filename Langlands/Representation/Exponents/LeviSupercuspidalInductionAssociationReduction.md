# The represented VI.5.4 Theorem from its two association implications

This module derives `LeviSupercuspidalInductionAssociationStatement` (Renard
VI.5.4, Theorem, without its two numerical bounds) from explicit premises. It
does not prove the theorem unconditionally.

The source is David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, VI.5.4 Theorem and proof, printed pp.173–175 /
PDF pp.179–181, registered as
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## The two implication statements

Both statements have exactly the binders of `LeviSupercuspidalInductionAssociationStatement`:
every nonarchimedean local field `k : Type u`, every connected reductive `G` with
its canonical point topology and explicit ambient instances, two actual rational
parabolics `P = MN` and `P' = M'N'` with rational Levis, matching geometric
unipotent radicals and multiplication isomorphisms, the canonical Levi point
topologies and instances, and irreducible `ρ`, `ρ'` with carriers in `Type v` whose
normalized Jacquet modules vanish along every proper actual parabolic. Each
assumes condition (i) of the Theorem in the published form: a point `g` of `G(k)`,
an isomorphism `φ : M ≅ M'` with `φ.hom ≫ l' ≫ p' = l ≫ p ≫ (G.innerIso g).hom`,
and a linear equivalence `T : ρ ≃ₗ[ℂ] ρ'` with
`T (ρ m x) = ρ' (rationalPoints.map φ.hom m) (T x)`.

- `LeviSupercuspidalAssociationHomStatement` concludes condition (ii): an actual
  smooth morphism `i_P^G ρ ⟶ i_{P'}^G ρ'` with a nonzero value.
- `LeviSupercuspidalAssociationFactorsStatement` concludes condition (iii):
  `HaveSameJordanHolderFactors` of the underlying representations of the two
  inductions.

These are the implications (i) ⇒ (ii) and (i) ⇒ (iii) of the Theorem, stated as
internal intermediate propositions. Renard proves the first with VI.5.3 (iii),
Lemma VI.3.6 and Frobenius reciprocity, and the second with the maximal-Levi case
and the factorization of Weyl elements into elementary ones
(Bernstein–Zelevinsky 1977, Lemma 2.17). The entry module
`LeviSupercuspidalInductionAssociationProof` supplies the two implications
via `leviSupercuspidalAssociationHom_of_filtration` and
`leviSupercuspidalAssociationFactors_of_sameLevi`.

## Assembly

`leviSupercuspidalInductionAssociation_of_inputs` proves the target from
`RepresentedGeometricLemmaStatement.{u, v}`,
`LeviInductionNoSupercuspidalSubquotientStatement.{u, v}` (VI.5.2),
`LeviCuspidalEmbeddingStatement.{u, max u v}` (VI.2.1) and the two statements
above at `{u, v}`.

- Finite length is `leviSupercuspidalInductionFiniteLength_of_geometricLemma`
  (module `LeviSupercuspidalInductionFiniteLengthReduction`).
- The induced representation is nonzero by the proved `leviInductionNontrivial`,
  since an irreducible representation has a nonzero carrier
  (`nontrivial_of_isIrreducible'`).
- `association_tfae_of_implications` (module
  `LeviAssociationElementary`) produces the ordered `List.TFAE` from
  (i) ⇒ (ii), (i) ⇒ (iii) and (iv) ⇒ (i); its own proofs give (ii) ⇒ (iv) and
  (iii) ⇒ (iv).
- (iv) ⇒ (i) is `leviCommonConstituentAssociation_of_geometricLemma`
  (module `LeviCommonConstituentAssociationReduction`), from the
  geometric lemma, VI.5.2 and VI.2.1.

All binders, universes, topologies and the written-out supercuspidality and
association conditions are those of the published target. The premises are full
published propositions or the two internal implication statements above; none is
proved in this module.
