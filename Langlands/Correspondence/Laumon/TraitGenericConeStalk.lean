import Langlands.Correspondence.Laumon.NearbyGenericStalk
import Langlands.Correspondence.Laumon.LocalFourierStalkEquivariance
import Langlands.Correspondence.Laumon.TraitGenericFibreNaturality
import Langlands.Correspondence.Laumon.TraitSpecializationCounitQuotient
import Langlands.Correspondence.Laumon.VanishingStalkActionComparison
import Langlands.Tactic.ApplyUnchecked

/-! # The identity-chart vanishing stalk of the arithmetic specialization cone -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Functor Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k
local notation "x₀" => traitStrictClosedPoint (k := k)
local notation "S₀" => chartConeMaps (ι := ι₀) f₀

/-- The chosen cones of specialization on the strict chart, with the maps
of `chartConeMaps`. -/
def chartVanishingCyclesFunctor {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    DΛ[Λ, strictChart ι f] ⥤ DΛ[Λ, strictChartSpecial ι f] where
  obj := chartVanishingCycles Λ f
  map := (chartConeMaps (ι := ι) f).map Λ
  map_id := (chartConeMaps_isSystem (ι := ι) f).1.2.1 Λ
  map_comp := (chartConeMaps_isSystem (ι := ι) f).1.2.2 Λ

/-- The coefficient complex of the identity-chart vanishing stalk at the
rational closed point. -/
def traitVanishingStalkFunctor :
    DΛ[Λ, T₀] ⥤ DerivedCategory (ModuleCat.{u + 1} (MonObj.Γ Λ)) :=
  L((strictChartProjection ι₀ f₀)^*⟦Λ⟧) ⋙ chartVanishingCyclesFunctor (ι := ι₀) Λ f₀ ⋙
    pointStalkFunctor Λ x₀

/-- The arithmetic action on the identity-chart vanishing stalk at the
rational closed point. -/
def traitVanishingStalkAction (B : DΛ[Λ, T₀]) (σ : Gal(endGenericClosure k/endField k)) :
    (traitVanishingStalkFunctor Λ).obj B ⟶ (traitVanishingStalkFunctor Λ).obj B :=
  rationalPointStalkAction Λ (vanishingCycles Λ (ι := ι₀) f₀ B) ((S₀).act Λ B)
    i₀ (Category.comp_id _) σ

private theorem triangle_second_arrow_comm {C : Type*} [Category C] [HasShift C ℤ]
    {T T' : Triangle C} (θ : T ⟶ T') {m₂ : T.obj₂ ⟶ T'.obj₂} {m₃ : T.obj₃ ⟶ T'.obj₃}
    (h₂ : θ.hom₂ = m₂) (h₃ : θ.hom₃ = m₃) :
    m₂ ≫ T'.mor₂ = T.mor₂ ≫ m₃ := by
  subst m₂
  subst m₃
  exact θ.comm₂.symm

private def nearbyToVanishing {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) :
    (traitNearbyModel ι f).nearbyCycles Λ ⟶ chartVanishingCyclesFunctor (ι := ι) Λ f where
  app B := (chartVanishingTriangle Λ f B).mor₂
  naturality B B' g := by
    obtain ⟨θ, _, h₂, h₃⟩ := (chartConeMaps_isSystem (ι := ι) f).1.1 Λ g
    apply_unchecked triangle_second_arrow_comm with [θ := θ] using [h₂, h₃]

private def nearbyToVanishingStalk :
    traitNearbyStalkFunctor (k := k) Λ ⟶ traitVanishingStalkFunctor Λ :=
  whiskerLeft L((strictChartProjection ι₀ f₀)^*⟦Λ⟧)
    (whiskerRight (nearbyToVanishing (ι := ι₀) Λ f₀) (pointStalkFunctor Λ x₀))

private def nearbyExtensionStalkIso :
    D((j₀)_!open⟦Λ⟧) ⋙ traitNearbyStalkFunctor Λ ≅
      D((j₀)_!open⟦Λ⟧) ⋙ traitVanishingStalkFunctor Λ :=
  NatIso.ofComponents (fun D =>
    (pointStalkFunctor Λ x₀).mapIso (@asIso _ _ _ _ _
      (isIso_chartVanishingTriangle_mor₂_openImmersionLowerShriek Λ D)))
    (fun g => (nearbyToVanishingStalk Λ).naturality (D((j₀)_!open⟦Λ⟧).map g))

private theorem rationalPointStalkAction_naturality
    {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    {C C' : DΛ[Λ, strictChartSpecial ι₀ f]}
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₀ = ι₀),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (g : C ⟶ C') (σ : Gal(endGenericClosure k/endField k))
    (w : act σ (strictRingGalois_comp_endStrictRingHom σ) ≫ g =
      L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map g ≫
        act' σ (strictRingGalois_comp_endStrictRingHom σ)) :
    let m := pointComplexMap Λ (L((rationalStrictChartPoint (f := f) x hx)^*⟦Λ⟧).map g)
    rationalPointStalkAction Λ C act x hx σ ≫ m =
      m ≫ rationalPointStalkAction Λ C' act' x hx σ := by
  dsimp only
  apply_unchecked pointStalkAction_naturality with [Λ := Λ, f := f,
    x := rationalStrictChartPoint (f := f) x hx, σ := σ,
    hσ := strictRingGalois_comp_endStrictRingHom σ, τ := strictResidueGalois (k := k) σ,
    hx := rationalStrictChartPoint_galois (f := f) x hx σ, act := act, act' := act', g := g]
    using [(inferInstance : IsCommMonObj Λ), w]

set_option maxHeartbeats 150000 in
private theorem nearbyExtensionStalkIso_hom_comm (D : DΛ[Λ, η₀])
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalNearbyStalkAction Λ (f := f₀) (D((j₀)_!open⟦Λ⟧).obj D) i₀ (Category.comp_id _) σ ≫
        ((nearbyExtensionStalkIso Λ).app D).hom =
      ((nearbyExtensionStalkIso Λ).app D).hom ≫
        traitVanishingStalkAction Λ (D((j₀)_!open⟦Λ⟧).obj D) σ := by
  let B := D((j₀)_!open⟦Λ⟧).obj D
  let hσ := strictRingGalois_comp_endStrictRingHom σ
  have hAct := (chartConeMaps_isSystem (ι := ι₀) f₀).2.1.1 Λ B
  have h := nearbyToVanishing_semilinear_of_isAction Λ (f := f₀) B ((S₀).act Λ B) hAct σ hσ
  let g := (chartVanishingTriangle Λ f₀ (strictChartPullback Λ ι₀ f₀ B)).mor₂
  have hn := zeta_type% (rationalPointStalkAction_naturality Λ (f := f₀) i₀ (Category.comp_id i₀)
    (nearbyCyclesAction Λ f₀ B) ((S₀).act Λ B) g σ (by
      apply_unchecked id with [] using [h]))
  have ha := rationalNearbyStalkAction_eq_rationalPointStalkAction Λ (f := f₀) B i₀
    (Category.comp_id _) σ
  apply_unchecked comm_of_eq_of_comm with [hβ := Eq.refl (traitVanishingStalkAction Λ B σ)]
    using [ha, hn]

section Constructible

variable (ℓ : ℕ) [Fact ℓ.Prime] [Finite k] [Fact (ringChar k ≠ ℓ)]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
set_option quotPrecheck false in
local notation "Inclusion" => (boundedConstructible (condensedRingObj Λℓ T₀)).ι
local notation "GenericCone" => traitSpecializationGenericConeFunctor (k := k) Λℓ

private def quotientStalkIso :
    Inclusion ⋙ traitVanishingStalkFunctor Λℓ ≅
      Inclusion ⋙ GenericCone ⋙ D((j₀)_!open⟦Λℓ⟧) ⋙ traitVanishingStalkFunctor Λℓ :=
  NatIso.ofComponents (fun B =>
    (pointStalkFunctor Λℓ x₀).mapIso (@asIso _ _ _ _ _
      (isIso_chartConeMaps_map_traitSpecializationCounitQuotient ℓ B.obj B.property)))
    (fun g => (whiskerRight (traitSpecializationCounitQuotient (k := k) Λℓ)
      (traitVanishingStalkFunctor Λℓ)).naturality ((Inclusion).map g))

set_option maxHeartbeats 150000 in
private theorem quotientStalkIso_hom_comm (B : Dᵇc(T₀)⟦Λℓ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    traitVanishingStalkAction Λℓ B.obj σ ≫ ((quotientStalkIso ℓ).app B).hom =
      ((quotientStalkIso ℓ).app B).hom ≫
        traitVanishingStalkAction Λℓ (D((j₀)_!open⟦Λℓ⟧).obj ((GenericCone).obj B.obj)) σ := by
  let hσ := strictRingGalois_comp_endStrictRingHom σ
  let q := (traitSpecializationCounitQuotient (k := k) Λℓ).app B.obj
  have h := ((chartConeMaps_isSystem (ι := ι₀) f₀).2.1.2 Λℓ q σ hσ).symm
  let B' := D((j₀)_!open⟦Λℓ⟧).obj ((GenericCone).obj B.obj)
  let g := (S₀).map Λℓ (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map q)
  apply_unchecked rationalPointStalkAction_naturality with [Λ := Λℓ, f := f₀,
    x := i₀, hx := Category.comp_id i₀, σ := σ,
    act := (S₀).act Λℓ B.obj, act' := (S₀).act Λℓ B', g := g]
    using [(inferInstance : IsCommMonObj Λℓ), h]

/-- The identity-chart vanishing stalk of a bounded constructible complex on the
origin trait is naturally isomorphic to the geometric generic fibre of its
arithmetic specialization cone. -/
def traitGenericConeStalkIso :
    Inclusion ⋙ GenericCone ⋙ traitGenericFibreFunctor Λℓ ≅
      Inclusion ⋙ traitVanishingStalkFunctor Λℓ :=
  isoWhiskerLeft (Inclusion ⋙ GenericCone) (traitGenericFibreComparisonNatIso Λℓ) ≪≫
    isoWhiskerLeft (Inclusion ⋙ GenericCone) (nearbyExtensionStalkIso Λℓ) ≪≫
    (quotientStalkIso (k := k) ℓ).symm

private theorem three_iso_hom_comm {C : Type*} [Category C] {A B C' D : C}
    (a : A ⟶ A) (b : B ⟶ B) (c : C' ⟶ C') (d : D ⟶ D)
    (e : A ≅ B) (f : B ≅ C') (g : D ≅ C')
    (he : a ≫ e.hom = e.hom ≫ b) (hf : b ≫ f.hom = f.hom ≫ c)
    (hg : d ≫ g.hom = g.hom ≫ c) :
    a ≫ (e ≪≫ f ≪≫ g.symm).hom = (e ≪≫ f ≪≫ g.symm).hom ≫ d := by
  have hg' : c ≫ g.inv = g.inv ≫ d := by
    rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% he, reassoc_of% hf, hg']

/-- The natural identity-chart comparison intertwines the arithmetic Galois
action on the two stalk complexes. -/
theorem traitGenericConeStalkIso_hom_comm (B : Dᵇc(T₀)⟦Λℓ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreAction Λℓ ((GenericCone).obj B.obj) σ ≫ ((traitGenericConeStalkIso ℓ).app B).hom =
      ((traitGenericConeStalkIso ℓ).app B).hom ≫ traitVanishingStalkAction Λℓ B.obj σ := by
  let D := (GenericCone).obj B.obj
  exact three_iso_hom_comm _ _ _ _ (traitGenericFibreComparisonIso Λℓ D)
    ((nearbyExtensionStalkIso Λℓ).app D) ((quotientStalkIso ℓ).app B)
    (traitGenericFibreAction_comp_comparison Λℓ D σ)
    (nearbyExtensionStalkIso_hom_comm Λℓ D σ) (quotientStalkIso_hom_comm ℓ B σ)

end Constructible

end Langlands.Henniart.Laumon
