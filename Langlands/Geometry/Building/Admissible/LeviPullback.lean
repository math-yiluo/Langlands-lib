import Langlands.Geometry.Building.Admissible.LeviChartAlignment
import Langlands.Geometry.Building.Admissible.LeviAdmissibleExistence

/-! # Pullback of an admissible map along a Levi inclusion -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {C : ValuationBuildingData M} {D : ValuationBuildingData H}
  {f : G ⟶ M} {m : M ⟶ H}
  {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ G}
  (ha : IsSplitComponent a) (hm : (torusCentralizer (a ≫ f ≫ m)).IsRepresentedBy m)
  (hmc : IsClosedSubgroup m)

include ha hm hmc in
/-- The torus of a target chart of the composite map lifts to a maximal split torus of the Levi. -/
private theorem exists_chart_factor_of_centralizer {g : rationalPoints G} {h : rationalPoints H}
    {t : B.S ⟶ D.S} (ht : IsChartTorusMap B D (f ≫ m) g h t) :
    ∃ (k : rationalPoints M) (σ : C.S ≅ D.S),
      IsChartTorusMap C D m k h σ.hom ∧ IsChartTorusMap B C f g k (t ≫ σ.inv) := by
  let j := D.i ≫ (H.innerIso h).hom
  have hj : IsMaximalSplitTorus j := D.isMaximalSplitTorus.comp_iso (H.innerIso h)
  obtain ⟨p, hp, _, _⟩ := ha.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  have hpa : CommGroupScheme.groupHom (p ≫ t) ≫ j = a ≫ f ≫ m := by
    change (CommGroupScheme.groupHom p ≫ CommGroupScheme.groupHom t) ≫
      D.i ≫ (H.innerIso h).hom = _
    rw [Category.assoc, ← ht, ← Category.assoc (CommGroupScheme.groupHom p) B.i,
      ← Category.assoc, hp, ha.isCentralSplitTorus.2.comp_innerIso_hom]
  have hjr := range_le_torusCentralizer_of_factor (a ≫ f ≫ m) j _ hpa
  let jM := hm.factorHom j hjr
  have hjc : jM ≫ m = j := hm.factorHom_comp j hjr
  have hjM : IsMaximalSplitTorus jM := IsMaximalSplitTorus.of_comp hmc (hjc.symm ▸ hj)
  let : Smooth M.X.hom := C.isConnectedReductive.smooth
  let : ConnectedSpace M.X.left := C.isConnectedReductive.connectedSpace
  let : Mono jM.hom.hom.left := mono_of_isMaximalSplitTorus hjM
  obtain ⟨k, s, hs⟩ := (maximalSplitTorusConjugacy F M C.isConnectedReductive).1
    C.S D.S C.i jM C.isMaximalSplitTorus hjM
  let σ := CommGroupScheme.isoOfGroupIso s
  have hσ : IsChartTorusMap C D m k h σ.hom := by
    change C.i ≫ (M.innerIso k).hom ≫ m = s.hom ≫ j
    rw [← Category.assoc, hs, Category.assoc, hjc]
  refine ⟨k, σ, hσ, ?_⟩
  change B.i ≫ (G.innerIso g).hom ≫ f =
    CommGroupScheme.groupHom (t ≫ σ.inv) ≫ C.i ≫ (M.innerIso k).hom
  apply hm.hom_ext
  simp only [Category.assoc]
  rw [hσ]
  change B.i ≫ (G.innerIso g).hom ≫ f ≫ m =
    (CommGroupScheme.groupHom t ≫ (DatumTransport.torusGrpIso σ).inv) ≫
      (DatumTransport.torusGrpIso σ).hom ≫ j
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact ht

include ha hm hmc in
/-- The image of an admissible map through the centralizer inclusion contains the image of
any admissible map for the composite. Pulling back gives an admissible map to the Levi. -/
theorem exists_isAdmissibleEnlargedMap_pullback
    {θ : B.EnlargedBuilding → D.EnlargedBuilding}
    {ψ : C.EnlargedBuilding → D.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B D (f ≫ m) θ)
    (hψ : IsAdmissibleEnlargedMap C D m ψ) (hinj : Function.Injective ψ)
    (hmax : IsMaximalSplitTorus (C.i ≫ m)) (hC : Function.Surjective C.enlargedTranslation)
    (hD : Function.Bijective D.enlargedTranslation) :
    ∃ ρ : B.EnlargedBuilding → C.EnlargedBuilding,
      IsAdmissibleEnlargedMap B C f ρ ∧ ∀ z, ψ (ρ z) = θ z := by
  have hchart (g : rationalPoints G) :
      ∃ (k : rationalPoints M) (t : B.S ⟶ C.S), IsChartTorusMap B C f g k t ∧
        ∃ b : B.EnlargedApartment → C.EnlargedApartment,
          (∀ x, θ (B.enlargedTranslatedApartmentMap g x) =
            ψ (C.enlargedTranslatedApartmentMap k (b x))) ∧
          ∀ v x, b (B.enlargedTranslation v +ᵥ x) =
            C.enlargedTranslation (cocharacterMapReal t v) +ᵥ b x := by
    obtain ⟨h, t, ht, b, hb, hvb⟩ := hθ.apartment g
    obtain ⟨k, σ, hσ, hsub⟩ := exists_chart_factor_of_centralizer (C := C) ha hm hmc ht
    obtain ⟨d, hd, hvd⟩ := hψ.exists_chartEquiv hmax hC hD hσ
    refine ⟨k, t ≫ σ.inv, hsub, d.symm ∘ b, ?_, ?_⟩
    · intro x
      rw [hb, hd, Function.comp_apply, d.apply_symm_apply]
    · intro v x
      apply d.injective
      change d (d.symm (b (B.enlargedTranslation v +ᵥ x))) =
        d (C.enlargedTranslation (cocharacterMapReal (t ≫ σ.inv) v) +ᵥ d.symm (b x))
      have hlinear :
          cocharacterMapReal σ.hom (cocharacterMapReal (t ≫ σ.inv) v) =
            cocharacterMapReal t v := by
        rw [← LinearMap.comp_apply, ← cocharacterMapReal_comp, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      rw [d.apply_symm_apply, hvb, hvd, d.apply_symm_apply, hlinear]
  have hrange (z : B.EnlargedBuilding) : ∃ w, ψ w = θ z := by
    obtain ⟨g, x, rfl⟩ := exists_enlargedTranslatedApartmentMap B z
    obtain ⟨k, _, _, b, hb, _⟩ := hchart g
    exact ⟨C.enlargedTranslatedApartmentMap k (b x), (hb x).symm⟩
  let ρ (z : B.EnlargedBuilding) := (hrange z).choose
  have hρ (z : B.EnlargedBuilding) : ψ (ρ z) = θ z := (hrange z).choose_spec
  refine ⟨ρ, ⟨?_, ?_⟩, hρ⟩
  · intro g z
    apply hinj
    rw [hρ, hθ.map_smul, hψ.map_smul, hρ]
    rfl
  · intro g
    obtain ⟨k, t, ht, b, hb, hv⟩ := hchart g
    refine ⟨k, t, ht, b, ?_, hv⟩
    intro x
    exact hinj ((hρ _).trans (hb x))

end Langlands.Geometry.Building.ValuationBuildingData
