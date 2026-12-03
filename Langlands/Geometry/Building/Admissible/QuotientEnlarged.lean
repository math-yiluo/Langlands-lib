import Langlands.BruhatTits.Cartan.CentralizerRealComparison
import Langlands.Geometry.Building.Admissible.LiftCondition
import Langlands.Geometry.Building.Admissible.Maps
import Langlands.Geometry.Building.CentralIsogenyTranslation
import Langlands.GroupScheme.Rational.CentralQuotientCenter
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusAssembly
import Langlands.Geometry.Building.Admissible.IsomorphismProof

/-! # Enlarged admissible maps for quotient homomorphisms -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {B' : ValuationBuildingData H} {f : G ⟶ H}

/-- The torus map of a quotient chart carries central directions to central directions. -/
theorem IsChartTorusMap.map_mem_rootAnnihilator_of_isQuotientHom
    {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : IsChartTorusMap B B' f g h φ) (hf : IsQuotientHom f)
    {v : V B.S} (hv : v ∈ rootAnnihilator B.i) :
    cocharacterMapReal φ v ∈ rootAnnihilator B'.i := by
  let : Flat f.hom.hom.left := hf.1
  let : Surjective f.hom.hom.left := ⟨hf.2⟩
  let : Smooth H.X.hom := B'.isConnectedReductive.smooth
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G B.isConnectedReductive).1
  obtain ⟨p, hp, -, -, hrange, -⟩ :=
    (relativeSplitCentralDirections F G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus).2.2.2.2.2.2 A a ha
  rw [rootAnnihilator, ← hrange] at hv
  obtain ⟨w, rfl⟩ := hv
  have he : CommGroupScheme.groupHom (p ≫ φ) ≫ B'.i ≫ (H.innerIso h).hom = a ≫ f := by
    change (CommGroupScheme.groupHom p ≫ CommGroupScheme.groupHom φ) ≫
      B'.i ≫ (H.innerIso h).hom = _
    rw [Category.assoc, ← hφ, reassoc_of% hp, ← Category.assoc a, ha.1.2.comp_innerIso_hom]
  have hc : IsCentral (CommGroupScheme.groupHom (p ≫ φ) ≫ B'.i) := by
    have hc' : IsCentral ((CommGroupScheme.groupHom (p ≫ φ) ≫ B'.i) ≫ (H.innerIso h).hom) := by
      rw [Category.assoc, he]
      exact ha.1.2.comp_flat_surjective f
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      hc'.comp_iso (H.innerIso h).symm
  have hr : (cocharacterMapReal (p ≫ φ)).range ≤ rootAnnihilator B'.i := by
    apply (range_cocharacterMapReal_le_rootAnnihilator_iff _ _).mpr
    intro ν α hα
    change gmEndEquiv F ((ν ≫ p ≫ φ) ≫ α) = 0
    rw [Category.assoc, root_restrict_eq_zero_of_isCentral B'.i _ ha.1.1.1 hc hα, comp_zero,
      map_zero]
  rw [← LinearMap.comp_apply, ← cocharacterMapReal_comp]
  exact hr (LinearMap.mem_range_self _ w)

/-- The product with the map on central factors of a reduced admissible map is enlarged
admissible. -/
theorem IsAdmissibleMap.prod_centralFactorMap {Φ : B.ReducedBuilding → B'.ReducedBuilding}
    (hΦ : IsAdmissibleMap B B' f Φ) :
    IsAdmissibleEnlargedMap B B' f (fun z => (Φ z.1, centralFactorMap f z.2)) where
  map_smul g z := Prod.ext (hΦ.map_smul g z.1) (centralFactorMap_smul f g z.2)
  apartment g := by
    obtain ⟨h, φ, hφ, a, ha, hlin⟩ := hΦ.apartment g
    refine ⟨h, φ, hφ, fun z => (a z.1, h⁻¹ • centralFactorMap f (g • z.2)), ?_, ?_⟩
    · intro z
      exact Prod.ext (ha z.1) (smul_inv_smul h _).symm
    · intro v z
      refine Prod.ext (hlin v z.1) ?_
      change h⁻¹ • centralFactorMap f (g • ((B.enlargedTranslation v).2 + z.2)) =
        (B'.enlargedTranslation (cocharacterMapReal φ v)).2 +
          h⁻¹ • centralFactorMap f (g • z.2)
      rw [hφ.enlargedTranslation_snd v]
      change centralFactorMap f
          ((B.enlargedTranslation v).2 + z.2 + (CentralFactor.translation G g).toAdd) +
            (CentralFactor.translation H h⁻¹).toAdd =
        centralFactorMap f (B.enlargedTranslation v).2 +
          (centralFactorMap f (z.2 + (CentralFactor.translation G g).toAdd) +
            (CentralFactor.translation H h⁻¹).toAdd)
      rw [add_assoc, map_add, add_assoc]

/-- Every translation of the enlarged apartment is induced by a real cocharacter of its
maximal split torus. -/
theorem enlargedTranslation_surjective (B : ValuationBuildingData G) :
    Function.Surjective B.enlargedTranslation := by
  intro ⟨x, c⟩
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective (p := rootAnnihilator B.i) x
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G B.isConnectedReductive).1
  obtain ⟨p, hp, -, -, hrange, -⟩ :=
    (relativeSplitCentralDirections F G B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus).2.2.2.2.2.2 A a ha
  obtain ⟨hinj, _⟩ := Langlands.GroupScheme.characterRestriction F G B.isConnectedReductive
    A a ha
  obtain ⟨w, hw⟩ := (BruhatTits.Cartan.restrictionEvaluation_bijective ha.1.1.1 a hinj).2
    (CentralFactor.dualEquiv G (c - (B.enlargedTranslation v).2))
  have hz : cocharacterMapReal p w ∈ rootAnnihilator B.i := by
    rw [rootAnnihilator, ← hrange]
    exact LinearMap.mem_range_self _ w
  have hc : (B.enlargedTranslation (cocharacterMapReal p w)).2 =
      c - (B.enlargedTranslation v).2 := by
    apply (CentralFactor.dualEquiv G).injective
    rw [← hw]
    refine AddMonoidHom.ext fun χ => ?_
    rw [enlargedTranslation_snd, eval_cocharacterMapReal]
    have hχ : p ≫ BruhatTits.Cartan.characterRestriction B.i χ =
        BruhatTits.Cartan.characterRestriction a χ := by
      change Additive.ofMul (CommGroupScheme.groupHom p ≫ B.i ≫ χ.toMul) =
        Additive.ofMul (a ≫ χ.toMul)
      rw [← hp, Category.assoc]
    rw [hχ]
    rfl
  refine ⟨cocharacterMapReal p w + v, ?_⟩
  rw [map_add]
  apply Prod.ext
  · change (Submodule.Quotient.mk (cocharacterMapReal p w) : TranslationSpace B.i) +
        Submodule.Quotient.mk v = x
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hz, zero_add, hv]
  · change (B.enlargedTranslation (cocharacterMapReal p w)).2 + (B.enlargedTranslation v).2 = c
    rw [hc, sub_add_cancel]

/-- A central displacement in an enlarged chart does not change the reduced target
coordinate. -/
private theorem chart_fst_central_independent
    (hf : IsQuotientHom f)
    {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ B'.S}
    (hφ : IsChartTorusMap B B' f g h φ) {a : B.EnlargedApartment → B'.EnlargedApartment}
    (ha : ∀ (v : V B.S) (z : B.EnlargedApartment),
      a (B.enlargedTranslation v +ᵥ z) =
        B'.enlargedTranslation (cocharacterMapReal φ v) +ᵥ a z)
    (x : B.Apartment) (c d : CentralFactor G) : (a (x, d)).1 = (a (x, c)).1 := by
  obtain ⟨v, hv⟩ := B.enlargedTranslation_surjective (0, d - c)
  have hv₀ : v ∈ rootAnnihilator B.i :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hv)
  have he : B.enlargedTranslation v +ᵥ (x, c) = (x, d) := by
    rw [hv]
    exact Prod.ext (zero_vadd _ _) (sub_add_cancel _ _)
  rw [← he, ha]
  change (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ
    (a (x, c)).1 = _
  rw [(Submodule.Quotient.mk_eq_zero _).mpr
    (hφ.map_mem_rootAnnihilator_of_isQuotientHom hf hv₀), zero_vadd]

/-- Quotient admissibility on enlarged buildings induces reduced admissibility and a
single central translation. -/
theorem IsAdmissibleEnlargedMap.exists_reduced_centralTranslate
    {Ψ : B.EnlargedBuilding → B'.EnlargedBuilding} (hΨ : IsAdmissibleEnlargedMap B B' f Ψ)
    (hf : IsQuotientHom f) :
    ∃ (Φ : B.ReducedBuilding → B'.ReducedBuilding) (w : CentralFactor H),
      IsAdmissibleMap B B' f Φ ∧
      ∀ z, Ψ z = B'.centralTranslate w (Φ z.1, centralFactorMap f z.2) := by
  let Φ : B.ReducedBuilding → B'.ReducedBuilding := fun y => (Ψ (y, 0)).1
  have hindep : ∀ y c, (Ψ (y, c)).1 = Φ y := by
    intro y c
    obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap y
    obtain ⟨h, φ, hφ, a, ha, hlin⟩ := hΨ.apartment g
    have hc := congrArg Prod.fst (ha (x, g⁻¹ • c))
    have h0 := congrArg Prod.fst (ha (x, g⁻¹ • (0 : CentralFactor G)))
    change (Ψ (g • B.apartmentMap x, g • (g⁻¹ • c))).1 =
      h • B'.apartmentMap (a (x, g⁻¹ • c)).1 at hc
    change (Ψ (g • B.apartmentMap x, g • (g⁻¹ • (0 : CentralFactor G)))).1 =
      h • B'.apartmentMap (a (x, g⁻¹ • (0 : CentralFactor G))).1 at h0
    rw [smul_inv_smul] at hc h0
    unfold Φ
    rw [hc, h0, chart_fst_central_independent hf hφ hlin]
  have hΦ : IsAdmissibleMap B B' f Φ := by
    constructor
    · intro g y
      have he := congrArg Prod.fst (hΨ.map_smul g (y, 0))
      change (Ψ (g • y, g • (0 : CentralFactor G))).1 = rationalPoints.map f g • Φ y at he
      rwa [hindep] at he
    · intro g
      obtain ⟨h, φ, hφ, a, ha, hlin⟩ := hΨ.apartment g
      refine ⟨h, φ, hφ, fun x => (a (x, 0)).1, ?_, ?_⟩
      · intro x
        have he := congrArg Prod.fst (ha (x, 0))
        change (Ψ (B.translatedApartmentMap g x, g • (0 : CentralFactor G))).1 = _ at he
        rwa [hindep] at he
      · intro v x
        have he := congrArg Prod.fst (hlin v (x, 0))
        change (a ((Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x,
          (B.enlargedTranslation v).2 + 0)).1 =
          (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ _ at he
        rwa [chart_fst_central_independent hf hφ hlin _ 0] at he
  obtain ⟨h, φ, hφ, a, ha, hlin⟩ := hΨ.apartment 1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty B.Apartment)
  let w := h • (a (x₀, 0)).2
  have ha_snd : ∀ (x : B.Apartment) (c : CentralFactor G),
      (a (x, c)).2 = centralFactorMap f c + (a (x₀, 0)).2 := by
    intro x c
    obtain ⟨v, hv⟩ := B.enlargedTranslation_surjective (x -ᵥ x₀, c)
    have hvadd : B.enlargedTranslation v +ᵥ (x₀, (0 : CentralFactor G)) = (x, c) := by
      rw [hv]
      exact Prod.ext (vsub_vadd _ _) (add_zero _)
    rw [← hvadd, hlin]
    change (B'.enlargedTranslation (cocharacterMapReal φ v)).2 + (a (x₀, 0)).2 = _
    rw [hφ.enlargedTranslation_snd v, congrArg Prod.snd hv]
  let Ψ₀ : B.EnlargedBuilding → B'.EnlargedBuilding :=
    fun z => (Φ z.1, centralFactorMap f z.2)
  refine ⟨Φ, w, hΦ, ?_⟩
  have hbase : ∀ z, Ψ (B.enlargedApartmentMap z) =
      B'.centralTranslate w (Ψ₀ (B.enlargedApartmentMap z)) := by
    intro z
    refine Prod.ext (hindep _ _) ?_
    have he := congrArg Prod.snd (ha z)
    change (Ψ (B.enlargedTranslatedApartmentMap 1 z)).2 = h • (a z).2 at he
    rw [enlargedTranslatedApartmentMap, one_smul] at he
    change (Ψ (B.enlargedApartmentMap z)).2 = centralFactorMap f z.2 + w
    rw [he, show (a z).2 = _ from ha_snd z.1 z.2]
    unfold w
    rw [CentralFactor.smul_eq, CentralFactor.smul_eq, add_sub_assoc]
  intro z
  obtain ⟨g, x, hx⟩ := B.exists_smul_apartmentMap z.1
  let zz : B.EnlargedApartment := (x, g⁻¹ • z.2)
  have hz : g • B.enlargedApartmentMap zz = z := Prod.ext hx (smul_inv_smul g z.2)
  change Ψ z = B'.centralTranslate w (Ψ₀ z)
  rw [← hz, hΨ.map_smul, hbase, ← B'.centralTranslate_smul]
  exact congrArg (B'.centralTranslate w)
    ((hΦ.prod_centralFactorMap).map_smul g (B.enlargedApartmentMap zz)).symm

end Langlands.Geometry.Building.ValuationBuildingData
