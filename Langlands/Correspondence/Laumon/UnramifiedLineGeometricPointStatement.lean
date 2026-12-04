import Langlands.Correspondence.Laumon.LocalFourierBaseChange

/-!
# The unramified line of a character at separably closed points

Let `χ` be an unramified character of the absolute Galois group of `k((t))`, `k` finite, and
`V = unramifiedLineComplex ℓ χ` the complex of its arithmetic line on `Spec k`. This module states
two facts about `V` at separably closed points, in the derived category of `ℚ̲̄_ℓ`-module objects
on the pro-étale site:

* `UnramifiedLineGeometricTrivialStatement`: the pullback of `V` to `Spec Ω`, for every separably
  closed field `Ω` over `k`, is isomorphic to the unit (a lisse line becomes constant over a
  separably closed field);
* `UnramifiedLineResidueScalarStatement`: on the strict residue field `k̄ = R^nr/(t)` of the strict
  target trait, the residue automorphism `τ` of `σ = completionRestriction k σ'` acts on the
  pullback of `V`, carried to the unit by any trivialization `T`, by the scalar `χ(σ')`: the
  endomorphism `pullbackTransportScalar` of the unit multiplies the degree-zero cohomology of the
  stalk complex by `χ(σ')`.

The scalar is built from the descent datum of a pullback along a map fixed by an endomorphism:
for `a : A ⟶ B`, `m : A ⟶ A` with `m ≫ a = a` and a complex `V` on `B`, the composition
isomorphism gives `Lm^* La^* V ⟶ La^* V`, and a trivialization `T : La^* V ≅ 𝟙` carries it to the
endomorphism `𝟙 ≅ Lm^* 𝟙 ≅ Lm^* La^* V ⟶ La^* V ≅ 𝟙` of the unit (`pullbackTransportScalar`).

Laumon (1987), (2.1.2)–(2.1.2.1) (sheaves on a field as Galois modules) and (2.5.2), printed
p. 165; Henniart (1988), §4.3.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Transport

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A B : Scheme.{u}} {a : A ⟶ B} {m : A ⟶ A} (h : m ≫ a = a)
  {V : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1})
    (condensedRingObj Λ B))}

/-- The descent datum `Lm^* La^* V ⟶ La^* V` of a pullback along a map `a` fixed by an
endomorphism `m` (`m ≫ a = a`), carried to the unit by a trivialization `T : La^* V ≅ 𝟙`: the
endomorphism `𝟙 ≅ Lm^* 𝟙 ≅ Lm^* La^* V ⟶ La^* V ≅ 𝟙` of the unit, formed with the unit
comparison of the monoidal functor `Lm^*` and the composition isomorphism
`L(m ≫ a)^* ≅ La^* ⋙ Lm^*` along `m ≫ a = a`. -/
def pullbackTransportScalar (T : L((a)^*⟦Λ⟧).obj V ≅ 𝟙_ _) :
    𝟙_ (DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology A) Ab.{u + 1})
      (condensedRingObj Λ A))) ⟶ 𝟙_ _ :=
  (Functor.Monoidal.εIso L((m)^*⟦Λ⟧)).hom ≫ L((m)^*⟦Λ⟧).map T.inv ≫
    (leftDerivedUpperStarCompOfEq Λ h).inv.app V ≫ T.hom

end Transport

section Residue

variable {k : Type u} [Field k]

/-- The residue automorphism `τ` of `σ` fixes the map `Spec k̄ ⟶ Spec k` of the strict residue
field: `Spec τ ≫ Spec (k ⟶ k̄) = Spec (k ⟶ k̄)`. -/
theorem strictResidueGalois_spec_comp_baseHom (σ : Gal(endGenericClosure k/endField k)) :
    Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) ≫
        Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) :=
  (Spec.map_comp (CommRingCat.ofHom (strictResidueBaseHom k))
    (CommRingCat.ofHom (strictResidueGalois (k := k) σ))).symm.trans
    (congrArg (fun h : k →+* strictResidueRing k => Spec.map (CommRingCat.ofHom h))
      (strictResidueGalois_comp_baseHom σ))

end Residue

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The unramified line is geometrically trivial** (Laumon (2.1.2)): for every unramified
character `χ` of the absolute Galois group of `k((t))`, `k` finite, and every separably closed
field `Ω` with a homomorphism `φ : k →+* Ω`, the pullback of `unramifiedLineComplex ℓ χ` along
`Spec Ω ⟶ Spec k` is isomorphic to the unit. -/
def UnramifiedLineGeometricTrivialStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (φ : k →+* Ω),
    Nonempty (L((Spec.map (CommRingCat.ofHom φ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (unramifiedLineComplex ℓ χ) ≅ 𝟙_ _)

/-- **The residue Galois action on the unramified line is the character** (Laumon (2.1.2.1),
(2.5.2)): for every unramified character `χ`, every `σ'` in the absolute Galois group of
`k((t))` with restriction `σ = completionRestriction k σ'` and residue automorphism
`τ = strictResidueGalois σ` of the strict residue field `k̄`, and every trivialization `T` of the
pullback of `unramifiedLineComplex ℓ χ` along `Spec k̄ ⟶ Spec k`, the action of `τ` carried to
the unit by `T` (`pullbackTransportScalar`) multiplies the degree-zero cohomology of the stalk
complex by `χ(σ')`. -/
def UnramifiedLineResidueScalarStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]
    (χ : LocalNumerical.ladicUnramifiedCharacters (LaurentSeries k)
      (SeparableClosure (LaurentSeries k)) ℓ)
    (σ' : Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k))
    (T : L((Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)))^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (unramifiedLineComplex ℓ χ) ≅ 𝟙_ _),
    ∀ v, ((DerivedCategory.homologyFunctor _ 0).map
      (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
        (pullbackTransportScalar (Profinite.padicAlgClRingObj ℓ)
          (strictResidueGalois_spec_comp_baseHom (completionRestriction k σ')) T))).hom v =
      Profinite.PadicAlgCl.constRingHom ℓ (χ.1 σ' : PadicAlgCl ℓ) • v

end Langlands.Henniart.Laumon
