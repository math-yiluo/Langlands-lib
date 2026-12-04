import Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement

/-!
# The square of a twist of vanishing cycles by a trivialized base line

For a system of maps `S` on the vanishing cycles of a chart over the end trait and a twist
`θ : Φ(B ⊗ W₀|_X) ⟶ Φ(B) ⊗ Li^* W` of vanishing cycles that is compatible with the
trivializations of `W` (`IsVanishingBaseLineTwist`, `IsVanishingBaseLineTrivialization`), this
module proves that the map `Φ(B') ⟶ Φ(B)` induced by `B' ≅ B ⊗ W₀|_X` and a trivialization
`t : W ≅ 𝟙` takes the arithmetic action on `Φ(B')` to the action on `Φ(B)` followed by
multiplication with the scalar `specialBaseLineActionScalar` of `t`
(`act_comp_map_baseLineTrivialization`). The computation is the general identity
`tensorHom_trivialization_eq` for a monoidal endofunctor.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Monoidal

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] (G : 𝒞 ⥤ 𝒞) [G.Monoidal]

/-- For a monoidal endofunctor `G`, maps `A : G Φ ⟶ Φ` and `a : G V ⟶ V`, and maps
`τ : V ⟶ 𝟙` and `τ' : 𝟙 ⟶ V` with `τ ≫ τ' = 𝟙 V` (so `τ'` is a retraction of `τ`), the map
`A ⊗ a` carried to `Φ ≅ Φ ⊗ 𝟙` by `τ` is `A` followed by multiplication with the endomorphism
`𝟙 ≅ G 𝟙 ⟶ G V ⟶ V ⟶ 𝟙` of the unit. -/
theorem tensorHom_trivialization_eq {Φ V : 𝒞} (A : G.obj Φ ⟶ Φ) (a : G.obj V ⟶ V)
    (τ : V ⟶ 𝟙_ 𝒞) (τ' : 𝟙_ 𝒞 ⟶ V) (hτ : τ ≫ τ' = 𝟙 V) :
    (Functor.Monoidal.μIso G Φ V).inv ≫ (A ⊗ₘ a) ≫ Φ ◁ τ ≫ (ρ_ Φ).hom =
      G.map (Φ ◁ τ ≫ (ρ_ Φ).hom) ≫ A ≫ (ρ_ Φ).inv ≫
        Φ ◁ ((Functor.Monoidal.εIso G).hom ≫ G.map τ' ≫ a ≫ τ) ≫ (ρ_ Φ).hom := by
  rw [CategoryTheory.Functor.map_comp, Functor.Monoidal.map_rightUnitor]
  simp only [Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
  congr 1
  rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc]
  have key : G.obj Φ ◁ G.map τ ≫ G.obj Φ ◁ Functor.OplaxMonoidal.η G ≫ A ▷ 𝟙_ 𝒞 =
      A ▷ G.obj V ≫ Φ ◁ G.map τ ≫ Φ ◁ Functor.OplaxMonoidal.η G := by
    rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp]
  simp only [MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% key]
  congr 1
  simp only [← whiskerLeft_comp_assoc, Functor.Monoidal.η_ε_assoc, ← Functor.map_comp_assoc, hτ]
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The square of a map `m = k₁ ≫ h₂` built from an equivariant map `k₁`, a map
`θ : Φ₂ ⟶ Φ ⊗ V` intertwining `A₂` with `A ⊗ a`, and `h₂ = θ` followed by `Φ ◁ τ` for
`τ : V ⟶ 𝟙` and by the right unitor, where `τ' : 𝟙 ⟶ V` satisfies `τ ≫ τ' = 𝟙 V`: it
intertwines `A'` with `A` followed by multiplication with the scalar of `a` carried by `τ`. -/
theorem comp_trivialization_square {Φ' Φ₂ Φ V : 𝒞} (A' : G.obj Φ' ⟶ Φ') (A₂ : G.obj Φ₂ ⟶ Φ₂)
    (A : G.obj Φ ⟶ Φ) (a : G.obj V ⟶ V) (τ : V ⟶ 𝟙_ 𝒞) (τ' : 𝟙_ 𝒞 ⟶ V) (hτ : τ ≫ τ' = 𝟙 V)
    (k₁ : Φ' ⟶ Φ₂) (θ : Φ₂ ⟶ Φ ⊗ V) (h₂ : Φ₂ ⟶ Φ) (m : Φ' ⟶ Φ) (hm : m = k₁ ≫ h₂)
    (hk : G.map k₁ ≫ A₂ = A' ≫ k₁)
    (hθ : G.map θ ≫ (Functor.Monoidal.μIso G Φ V).inv ≫ (A ⊗ₘ a) = A₂ ≫ θ)
    (hh : h₂ = θ ≫ Φ ◁ τ ≫ (ρ_ Φ).hom) :
    A' ≫ m = G.map m ≫ A ≫ (ρ_ Φ).inv ≫
      Φ ◁ ((Functor.Monoidal.εIso G).hom ≫ G.map τ' ≫ a ≫ τ) ≫ (ρ_ Φ).hom := by
  subst hm
  rw [← reassoc_of% hk, hh, ← reassoc_of% hθ, tensorHom_trivialization_eq G A a τ τ' hτ]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

/-- The value of a composite under a functor to modules, on an element. -/
theorem map_comp_apply {𝒟 : Type*} [Category 𝒟] {R : Type*} [Ring R] (F : 𝒟 ⥤ ModuleCat R)
    {X Y Z : 𝒟} (g : X ⟶ Y) (h : Y ⟶ Z) (v : F.obj X) :
    (F.map (g ≫ h)).hom v = (F.map h).hom ((F.map g).hom v) := by
  simp

end Monoidal

/-- A functorial system of maps on the vanishing cycles sends isomorphisms to isomorphisms. -/
theorem VanishingCyclesMaps.isIso_map {k : Type u} [Field k] {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    (S : VanishingCyclesMaps ι f) (hF : S.IsFunctorial)
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') [IsIso g] :
    IsIso (S.map Λ g) :=
  ⟨S.map Λ (inv g), by rw [← hF.2.2 Λ g (inv g), IsIso.hom_inv_id, hF.2.1 Λ],
    by rw [← hF.2.2 Λ (inv g) g, IsIso.inv_hom_id, hF.2.1 Λ]⟩

section Scalar

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  {W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))}
  {S : VanishingCyclesMaps (endStrictRingHom k) f}
  (hF : S.IsFunctorial) (hE : S.IsEquivariant) {hW : IsDualizable (strictBaseLine f Λ W₀)}
  {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X))} (κ : B' ≅ B ⊗ chartBaseLine f Λ W₀)
  {θB : vanishingCycles Λ (ι := endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀) ⟶
    vanishingCycles Λ (ι := endStrictRingHom k) f B ⊗
      L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)}
  (htw : IsVanishingBaseLineTwist f Λ W₀ S hW B θB)
  (htr : IsVanishingBaseLineTrivialization f Λ W₀ S B θB)
  (t : strictBaseLine f Λ W₀ ≅ 𝟙_ _) (σ : Gal(endGenericClosure k/endField k))

set_option quotPrecheck false
local notation "Li" => L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
local notation "Us" =>
  L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧)
local notation "hσσ" => strictRingGalois_comp_endStrictRingHom σ

/-- `specialBaseLineActionScalar` written out. -/
theorem specialBaseLineActionScalar_eq : specialBaseLineActionScalar f Λ W₀ t σ hσσ =
    (Functor.Monoidal.εIso Us).hom ≫ (Us).map ((Functor.Monoidal.εIso Li).hom ≫ (Li).map t.inv) ≫
      specialFibreAction Λ f (chartBaseLine f Λ W₀) σ hσσ ≫ (Li).map t.hom ≫
      (Functor.Monoidal.εIso Li).inv := rfl

/-- The trivialization `Li^* W ≅ Li^* 𝟙 ≅ 𝟙` followed by its inverse is the identity. -/
theorem specialBaseLineTrivialization_hom_inv :
    ((Li).map t.hom ≫ (Functor.Monoidal.εIso Li).inv) ≫
      ((Functor.Monoidal.εIso Li).hom ≫ (Li).map t.inv) = 𝟙 _ :=
  ((Li).mapIso t ≪≫ (Functor.Monoidal.εIso Li).symm).hom_inv_id

set_option maxHeartbeats 800000 in
include hF hE htw htr in
/-- The square of the twist, with the scalar written out: a map `B' ≅ B ⊗ W₀|_X` followed by a
trivialization of `W` induces a map `Φ(B') ⟶ Φ(B)` taking the action on `Φ(B')` to the action on
`Φ(B)` followed by multiplication with the scalar, for a twist `θ` of vanishing cycles compatible
with the trivializations. -/
theorem act_comp_map_baseLineTrivialization_aux :
    S.act Λ B' σ hσσ ≫
        S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom ≫
          (strictBaseLineTrivialization f Λ W₀ B t).hom) =
      (Us).map (S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom ≫
            (strictBaseLineTrivialization f Λ W₀ B t).hom)) ≫
        S.act Λ B σ hσσ ≫
        (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).inv ≫
        vanishingCycles Λ (ι := endStrictRingHom k) f B ◁
          ((Functor.Monoidal.εIso Us).hom ≫ (Us).map ((Functor.Monoidal.εIso Li).hom ≫ (Li).map t.inv) ≫
            specialFibreAction Λ f (chartBaseLine f Λ W₀) σ hσσ ≫ (Li).map t.hom ≫
            (Functor.Monoidal.εIso Li).inv) ≫
        (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).hom :=
  comp_trivialization_square Us _ _ _ _
    ((Li).map t.hom ≫ (Functor.Monoidal.εIso Li).inv)
    ((Functor.Monoidal.εIso Li).hom ≫ (Li).map t.inv)
    (specialBaseLineTrivialization_hom_inv t)
    _ θB _ _ (hF.2.2 Λ _ _) (hE.2 Λ κ.hom σ hσσ) (htw.2.2 σ) (htr t)

include hF hE htw htr in
/-- The square of the twist: a map `B' ≅ B ⊗ W₀|_X` followed by a trivialization of `W` induces
a map `Φ(B') ⟶ Φ(B)` taking the action on `Φ(B')` to the action on `Φ(B)` followed by
multiplication with `specialBaseLineActionScalar`. -/
theorem act_comp_map_baseLineTrivialization :
    S.act Λ B' σ hσσ ≫
        S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom ≫
          (strictBaseLineTrivialization f Λ W₀ B t).hom) =
      (Us).map (S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map κ.hom ≫
            (strictBaseLineTrivialization f Λ W₀ B t).hom)) ≫
        S.act Λ B σ hσσ ≫
        (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).inv ≫
        vanishingCycles Λ (ι := endStrictRingHom k) f B ◁
          specialBaseLineActionScalar f Λ W₀ t σ hσσ ≫
        (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).hom :=
  (act_comp_map_baseLineTrivialization_aux hF hE κ htw htr t σ).trans
    (congrArg (fun r => (Us).map (S.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map
          κ.hom ≫ (strictBaseLineTrivialization f Λ W₀ B t).hom)) ≫
        S.act Λ B σ hσσ ≫ (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).inv ≫
        vanishingCycles Λ (ι := endStrictRingHom k) f B ◁ r ≫
        (ρ_ (vanishingCycles Λ (ι := endStrictRingHom k) f B)).hom)
      (specialBaseLineActionScalar_eq t σ).symm)

end Scalar

end Langlands.Henniart.Laumon
