import Langlands.Correspondence.Laumon.VanishingCycles
import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.Correspondence.Laumon.StrictTargetTraitUnit

/-!
# Nearby and vanishing cycles of the unit on the identity chart

The theorem `strictIdentityTraitCycles` proves `StrictIdentityTraitCyclesStatement`: on the
identity chart of the end trait, with finite coefficients `T`, specialization
`Li^* Λ ⟶ ΨΛ` is invertible, `ΦΛ = 0`, and the arithmetic action on `ΨΛ` corresponds under
specialization to the trivial action given by the unit isomorphisms.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

section Unit

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

set_option maxHeartbeats 400000 in
/-- **The specialization unit of a chart along an isomorphism is invertible**, with finite
coefficients `T`. If `f : X ⟶ Spec A` is an isomorphism, the structure map of the chart to the
strict target trait and the map of the geometric generic fibre to `Spec Ω_s` are isomorphisms;
they form a morphism from the model of the geometric generic fibre of the chart to the strict
target trait (`NearbyCyclesModel.Hom.toOfTrait`) with invertible pullback exchange, and the
specialization unit of the strict target trait is invertible
(`isIso_unit_strictTargetTrait`). -/
theorem isIso_unit_traitNearbyModel_of_isIso {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsIso f] :
    IsIso ((traitNearbyModel ι f).unit (Profinite.continuousMapRingObj T)) := by
  have hN := isIso_unit_strictTargetTrait T k
  unfold strictTargetTrait at hN
  have hj : (traitNearbyModel ι f).j ≫ strictChartStructure ι f =
      pullback.snd (strictChartGenericPoint ι f)
          (Spec.map (CommRingCat.ofHom
            (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        Spec.map (CommRingCat.ofHom (strictGenericHom k)) := by
    have h1 : pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k) ≫
        strictChartStructure ι f = strictChartGenericPoint ι f ≫ strictTraitGenericPoint k :=
      pullback.condition
    have h2 : pullback.fst (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
          strictChartGenericPoint ι f =
        pullback.snd (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))) :=
      pullback.condition
    have h3 : Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (endGenericClosure k))) ≫
        strictTraitGenericPoint k = Spec.map (CommRingCat.ofHom (strictGenericHom k)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    change (pullback.fst (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
          (algebraMap (endUnramifiedField k) (endGenericClosure k)))) ≫
        pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)) ≫
      strictChartStructure ι f = _
    rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc, h3]
  have hi : (traitNearbyModel ι f).i ≫ strictChartStructure ι f =
      pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k) ≫
        Spec.map (CommRingCat.ofHom (strictResidue k)) :=
    pullback.condition
  let φ := NearbyCyclesModel.Hom.toOfTrait (traitNearbyModel ι f) (strictGenericHom k)
    (strictResidue k) (strictChartStructure ι f) (pullback.snd _ _) (pullback.snd _ _) hj hi
  have : IsIso φ.total := inferInstanceAs (IsIso (strictChartStructure ι f))
  have : IsIso φ.generic := inferInstanceAs (IsIso (pullback.snd (strictChartGenericPoint ι f)
    (Spec.map (CommRingCat.ofHom (algebraMap (endUnramifiedField k) (endGenericClosure k))))))
  have := NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso
    (Profinite.continuousMapRingObj T) φ
  have : IsIso ((traitNearbyModel ι f).toGeneric.unit (Profinite.continuousMapRingObj T)) :=
    @NearbyCyclesModel.Hom.isIso_unit_of_isIso_pullbackExchange_app _ _ _ _ _ _ _ _ _ _ _ φ
      (by exact_mod_proofs hN) inferInstance
  exact NearbyCyclesModel.isIso_unit_of_isIso_unit_toGeneric _ _

end Unit

section Coherence

/-- The unit computation behind the arithmetic action on `ΨΛ`, in arbitrary categories: given
isomorphisms `Up : P ≅ e`, `Ui : Fi e ≅ e'`, `Us : Fs e' ≅ e'`, `UG : FG e ≅ e` and a natural
transformation `ψ : Fi ⋙ Fs ⟶ FG ⋙ Fi` which at `e` is the composite of the unit isomorphisms,
the composite `ψ_P ≫ Fi(c)` with `c = FG(Up) ≫ UG ≫ Up⁻¹` is the composite of the unit
isomorphisms `Fs Fi P ≅ e' ≅ Fi P`. -/
theorem comp_map_eq_unitIso_aux {C D : Type*} {_ : Category C} {_ : Category D} (Fi : C ⥤ D)
    (Fs : D ⥤ D) (FG : C ⥤ C) {e P : C} {e' Q : D} (Up : P ≅ e) (Ui : Fi.obj e ≅ e') (Us : Fs.obj e' ≅ e')
    (UG : FG.obj e ≅ e) (S : Fi.obj P ≅ e') (hS : S = Fi.mapIso Up ≪≫ Ui)
    (ψ : Fi ⋙ Fs ⟶ FG ⋙ Fi) (hψ : ψ.app e = Fs.map Ui.hom ≫ Us.hom ≫ Ui.inv ≫ Fi.map UG.inv)
    (c : FG.obj P ⟶ P) (hc : c = FG.map Up.hom ≫ UG.hom ≫ Up.inv) (n : Fi.obj P ⟶ Q) :
    ψ.app P ≫ Fi.map c ≫ n = (Fs.mapIso S ≪≫ Us ≪≫ S.symm).hom ≫ n := by
  subst hc hS
  have hn : ψ.app P ≫ Fi.map (FG.map Up.hom) = Fs.map (Fi.map Up.hom) ≫ ψ.app e :=
    (ψ.naturality Up.hom).symm
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, hψ]
  simp

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- At the tensor unit, the inverse of the composition isomorphism
`L(pq)^* ≅ Lq^* ⋙ Lp^*` of a factorization `p ≫ q = pq` is the composite of the unit
isomorphisms `Lp^* Lq^* Λ ≅ Λ ≅ L(pq)^* Λ`. -/
theorem leftDerivedUpperStarCompOfEq_inv_app_unit {B₀ B₁ B₂ : Scheme.{u}} {p : B₀ ⟶ B₁}
    {q : B₁ ⟶ B₂} {pq : B₀ ⟶ B₂} (h : p ≫ q = pq) :
    (leftDerivedUpperStarCompOfEq Λ h).inv.app _ =
      L((p)^*⟦Λ⟧).map (leftDerivedUpperStarUnitIso Λ q).hom ≫
        (leftDerivedUpperStarUnitIso Λ p).hom ≫ (leftDerivedUpperStarUnitIso Λ pq).inv := by
  subst h
  rw [← Category.assoc, Iso.eq_comp_inv, ← leftDerivedUpperStarComp_hom_app_unit Λ p q]
  exact Iso.inv_hom_id_app_assoc (leftDerivedUpperStarComp Λ p q) _ _

set_option maxHeartbeats 1000000 in
/-- The unit computation of the arithmetic action, with four comparisons replaced by variables
under their defining equations: the pullback comparison `ψ` of the special square, the inverse `c`
of the composition isomorphism at the unit, the special-fibre unit isomorphism `S` and the unit
isomorphism `Us` of `s_σ`. Specialization `nearbySpecialization Λ f (𝟙_ _)` is not abstracted: it
is the common final morphism of both sides. -/
private theorem nearbySpecialization_nearbyCyclesAction_unit_core {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (ψ : _) (hψ : ψ = pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i)
    (c : _) (hc : c = (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app
      (𝟙_ (DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)))))
    (S : _) (hS : S = specialFibreUnitIso Λ f)
    (Us : _) (hUs : Us = leftDerivedUpperStarUnitIso Λ (strictChartSpecialGalois f σ hσ)) :
    ψ.hom.app _ ≫ L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map c ≫ nearbySpecialization Λ f (𝟙_ _) =
      ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapIso S ≪≫ Us ≪≫ S.symm).hom ≫
        nearbySpecialization Λ f (𝟙_ _) := by
  obtain ⟨Up, hUp⟩ : ∃ Up, leftDerivedUpperStarUnitIso Λ (strictChartProjection ι f) = Up :=
    ⟨_, rfl⟩
  obtain ⟨Ui, hUi⟩ : ∃ Ui, leftDerivedUpperStarUnitIso Λ (traitNearbyModel ι f).i = Ui :=
    ⟨_, rfl⟩
  obtain ⟨UG, hUG⟩ : ∃ UG, leftDerivedUpperStarUnitIso Λ (strictChartGalois f σ hσ) = UG :=
    ⟨_, rfl⟩
  have hS' : S = (L(((traitNearbyModel ι f).i)^*⟦Λ⟧)).mapIso Up ≪≫ Ui := by
    subst hS hUp hUi
    rfl
  have hψ' : ψ.hom.app _ = L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map Ui.hom ≫ Us.hom ≫
      Ui.inv ≫ L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map UG.inv := by
    subst hψ hUi hUs hUG
    exact pullbackSquareComparison_hom_app_unit Λ _
  have hc' : c = L((strictChartGalois f σ hσ)^*⟦Λ⟧).map Up.hom ≫ UG.hom ≫ Up.inv := by
    subst hc hUp hUG
    exact leftDerivedUpperStarCompOfEq_inv_app_unit Λ _
  exact comp_map_eq_unitIso_aux _ _ _ Up Ui Us UG S hS' ψ.hom hψ' c hc' _

/-- **Specialization at the unit intertwines the arithmetic action with the unit isomorphisms**:
for every chart, the action of `σ` on `ΨΛ` corresponds under specialization to the composite of
the unit isomorphisms `Ls_σ^* Li^* Lp^* Λ ≅ Λ ≅ Li^* Lp^* Λ`. -/
theorem nearbySpecialization_nearbyCyclesAction_unit {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (nearbySpecialization Λ f (𝟙_ _)) ≫
        nearbyCyclesAction Λ f (𝟙_ _) σ hσ =
      ((L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapIso (specialFibreUnitIso Λ f) ≪≫
          leftDerivedUpperStarUnitIso Λ (strictChartSpecialGalois f σ hσ) ≪≫
          (specialFibreUnitIso Λ f).symm).hom ≫
        nearbySpecialization Λ f (𝟙_ _) := by
  refine (nearbySpecialization_nearbyCyclesAction Λ f _ σ hσ).trans ?_
  exact nearbySpecialization_nearbyCyclesAction_unit_core Λ f σ hσ _ rfl _ rfl _ rfl _ rfl

end Coherence

section Main

variable (T : Type) [TopologicalSpace T] [CommRing T] [IsTopologicalRing T] [DiscreteTopology T]
  [Finite T]

/-- With finite coefficients, specialization of the unit on the chart along an isomorphism is
invertible: at the unit it is the specialization unit of the model up to a unit isomorphism
(`chartSpecialization_unit`). -/
theorem isIso_chartSpecialization_unit_of_isIso {A : Type u} [CommRing A]
    (ι : A →+* endStrictRing k) {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsIso f] :
    IsIso (chartSpecialization (Profinite.continuousMapRingObj T) (ι := ι) f (𝟙_ _)) := by
  have h := isIso_unit_traitNearbyModel_of_isIso T ι f
  rw [chartSpecialization_unit] at h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T) (traitNearbyModel ι f).i).inv
    _ inferInstance h

/-- With finite coefficients, specialization `Li^* Lp^* Λ ⟶ Ψ(Lp^* Λ)` of the unit along an
isomorphism `f` is invertible: by naturality of specialization it agrees with specialization at
the unit up to the unit isomorphism `Lp^* Λ ≅ Λ`. -/
theorem isIso_nearbySpecialization_unit_of_isIso {A : Type u} [CommRing A]
    (ι : A →+* endStrictRing k) {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsIso f] :
    IsIso (nearbySpecialization (Profinite.continuousMapRingObj T) (ι := ι) f (𝟙_ _)) := by
  have := isIso_chartSpecialization_unit_of_isIso T ι f
  have h := chartSpecialization_naturality (Profinite.continuousMapRingObj T) (ι := ι) f
    (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
      (strictChartProjection ι f)).hom
  have h' : IsIso (nearbySpecialization (Profinite.continuousMapRingObj T) (ι := ι) f (𝟙_ _) ≫
      ((traitNearbyModel ι f).nearbyCycles (Profinite.continuousMapRingObj T)).map
        (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
          (strictChartProjection ι f)).hom) := by
    have e : nearbySpecialization (Profinite.continuousMapRingObj T) (ι := ι) f (𝟙_ _) ≫
        ((traitNearbyModel ι f).nearbyCycles (Profinite.continuousMapRingObj T)).map
          (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
            (strictChartProjection ι f)).hom =
        L(((traitNearbyModel ι f).i)^*⟦Profinite.continuousMapRingObj T⟧).map
          (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
            (strictChartProjection ι f)).hom ≫
          chartSpecialization (Profinite.continuousMapRingObj T) (ι := ι) f (𝟙_ _) := h
    rw [e]
    exact IsIso.comp_isIso' (Iso.isIso_hom
      (L(((traitNearbyModel ι f).i)^*⟦Profinite.continuousMapRingObj T⟧).mapIso
        (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
          (strictChartProjection ι f)))) this
  exact IsIso.of_isIso_comp_right _
    (((traitNearbyModel ι f).nearbyCycles (Profinite.continuousMapRingObj T)).map
      (leftDerivedUpperStarUnitIso (Profinite.continuousMapRingObj T)
        (strictChartProjection ι f)).hom)

/-- With finite coefficients, the vanishing cycles of the unit along an isomorphism `f` vanish:
they are the third vertex of a distinguished triangle on an isomorphism. -/
theorem isZero_vanishingCycles_unit_of_isIso {A : Type u} [CommRing A]
    (ι : A →+* endStrictRing k) {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsIso f] :
    IsZero (vanishingCycles (Profinite.continuousMapRingObj T) (ι := ι) f (𝟙_ _)) :=
  Triangle.isZero₃_of_isIso₁ _ (chosenCoconeTriangle_distinguished _)
    (isIso_nearbySpecialization_unit_of_isIso T ι f)

end Main

/-- **Nearby and vanishing cycles of the unit on the identity chart of the end trait**, with
finite coefficients: specialization `Li^* Λ ⟶ ΨΛ` is invertible, `ΦΛ = 0`, and the arithmetic
action on `ΨΛ` corresponds under specialization to the composite of the unit isomorphisms. -/
theorem strictIdentityTraitCycles : StrictIdentityTraitCyclesStatement.{u} := by
  intro T _ _ _ _ _ k _ _
  exact ⟨isIso_nearbySpecialization_unit_of_isIso T (endStrictRingHom k) (𝟙 _),
    isZero_vanishingCycles_unit_of_isIso T (endStrictRingHom k) (𝟙 _),
    fun σ hσ => nearbySpecialization_nearbyCyclesAction_unit _ (𝟙 _) σ hσ⟩

end Langlands.Henniart.Laumon
