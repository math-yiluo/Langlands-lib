# Point classes of Mumford maps restricted to antidiagonal sections

Lean module: `Langlands.AlgebraicGeometry.Picard.MumfordPointClassAntidiagonal`, namespace
`Langlands.AbelianScheme.MumfordPicardClass`.

The module `Langlands.AlgebraicGeometry.Picard.MumfordMapPicardClass` defines
`pointClass P A W p`. For a point `p : T ⟶ A^∨` of the dual abelian scheme, it is the class
in the Picard group of `T ×_S A` of the rigidified line bundle classified by `p`. This
module adds four kinds of facts about these classes: how they change under the dual of a
homomorphism, their triviality along the unit section, the sections `t ↦ (t, -x t)`, and
the restriction of the class of a Mumford map along such a section. They are the inputs of
the antidiagonal argument in `Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof`.

Here `Group.pullback` is the pullback of Picard classes along a morphism of schemes
(`Langlands.AlgebraicGeometry.Picard.Group.pullback`).

## Declarations

- `pointClass_dualSchemeMap_hom P f WA WB p`: for a homomorphism `f : A ⟶ B` and a point
  `p` of `B^∨`, the class of `p ≫ dualSchemeMap homPicardZeroPullback f` (a point of
  `A^∨`) is the pullback of the class of `p` along `(homFamilySpaceMap f).app T`, the map
  `T ×_S A → T ×_S B`, `(t, a) ↦ (t, f a)`. This extends the Library's
  `pointClass_dualSchemeMap`, which treats endomorphisms, to homomorphisms between two
  abelian schemes. The proof is the same: `dualPointClass_dualSchemeMap` identifies the
  classified family, and `RigidifiedLineBundle.pullbackForgetIso` compares the bundles.
- `pointClass_relativeSection P W p`: every point class pulls back to zero along the unit
  section `t ↦ (t, e)` of `T ×_S A → T`, because the classified families are rigidified
  along it.
- `negSection A x`: for a point `x : T ⟶ A.X`, the section `t ↦ (t, -x t)` of
  `T ×_S A → T`, built as `pullback.lift (𝟙 T.left) (x⁻¹).left`. The lemmas
  `negSection_fst` and `negSection_snd` give its two projections.
- `negSection_homFamilySpaceMap f x`: composing `negSection A x` with
  `(homFamilySpaceMap f).app T` gives `negSection B (x ≫ (groupHom f).hom.hom)`, since
  homomorphisms commute with inversion (`GrpObj.inv_comp`).
- `negSection_one`: the section of the unit point is the unit section.
- `negSection_pointMap_addition`, `negSection_pointMap_fst`, `negSection_pointMap_snd`:
  composing `negSection A x` with the map `(relativeSpace A.X.hom).map x`, from
  `T ×_S A` to `A ×_S A`, gives the point `t ↦ (x t, -x t)`. Its sum is the unit, and its
  two components are `x` and `x⁻¹`.
- `group_pullback_pullback f g a`: pulling back along `g` and then along `f` is pulling
  back along `f ≫ g`.
- `pullback_negSection_pointClass_mumford P k A W L B evaluationB M evaluation x`: over a
  field `k`, let `L` be a line bundle on `A` presented with normalization data, and let
  `φ_L` be its Mumford map (`mumfordSchemeMapOfLineBundle`). For a point `x : T ⟶ A.X`,
  the class of `x ≫ φ_L` pulls back along `negSection A x` to
  `-(x^*[L] + (x⁻¹)^*[L])`.

  Proof. By `pointClass_comp`, the class of `x ≫ φ_L` is the pullback of the class of the
  normalized Mumford family along `(relativeSpace A.X.hom).map x`. By
  `classOf_mumfordFamily`, over a field, that class is `m^*[L] - p₁^*[L] - p₂^*[L]` on
  `A ×_S A`. Pull the three terms back along `t ↦ (x t, -x t)`:
  - the first gives `e^*[L]` pulled back to `T`, which is zero because line bundles on the
    spectrum of a field are trivial (`fieldLineBundleTriviality`);
  - the others give `x^*[L]` and `(x⁻¹)^*[L]`.

## Provenance

These identities implement, for points of arbitrary test objects, the step in the proof of
Lemma (2.19) of Edixhoven, van der Geer and Moonen, *Abelian Varieties* (registered as
`edixhoven-vandergeer-moonen-abelian-varieties-draft`), printed p. 23 (PDF p. 27). That
lemma states that `K(L)` is finite for ample `L`. Its proof pulls the Mumford bundle
`Λ(L′)` back along `(1, -1) : Y → Y × Y` and obtains that `L′ ⊗ (-1)^*L′` is trivial on
`Y`. In the Lean statement `pullback_negSection_pointClass_mumford`, the antidiagonal
`(1, -1)` becomes the section `t ↦ (t, -x t)` attached to a point `x : T ⟶ A`. The other
lemmas are the bookkeeping needed to move such sections and classes along homomorphisms
and dual maps.
