import Langlands.Geometry.Building.Admissible.SpecialLinearExampleStatement
import Langlands.Geometry.Building.KPSplitTorusBuildingProof
import Langlands.Geometry.Building.CentralIsogenyCentralizer
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof
import Langlands.GroupScheme.Rational.CentralSurjectionMaximalSplitTorusImageProof
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs

/-! # The diagonal torus of `SL₂` in reduced and enlarged buildings -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel
open Langlands.BruhatTits

namespace Langlands.Geometry.Building

open ValuationBuildingData

private theorem rootAnnihilator_eq_bot_of_isSemisimple {F : Type u} [Field F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ H}
    (hH : IsSemisimple H) (hi : IsMaximalSplitTorus i) : rootAnnihilator i = ⊥ := by
  have : Smooth H.X.hom := hH.isConnectedReductive.smooth
  have : Finite (relativeRoots i) := (hi.1.1.finite_relativeRoots i).to_subtype
  apply bot_unique
  change RealTorusSpace.rootAnnihilator S (relativeRoots i) ≤ ⊥
  rw [rootAnnihilator_le_iff_integral]
  intro ν hν
  rw [hH.cocharacter_eq_zero_of_annihilates_relativeRoots hi.1.1 hi.1.2 ν hν]
  simp

set_option maxHeartbeats 2500000 in
private theorem splitTorusInSemisimpleBuilding {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom] [IsAffineHom H.X.hom]
    (BT : ValuationBuildingData T.toGrp) (BH : ValuationBuildingData H) (e : T.toGrp ⟶ H)
    (he : IsMaximalSplitTorus e) (hsemisimple : IsSemisimple H)
    (hcharts : BH.HasTorusApartmentCorrespondence) (hnonzero : ∃ v : V T, v ≠ 0) :
    (¬ ∃ Φ : BT.ReducedBuilding → BH.ReducedBuilding, IsAdmissibleMap BT BH e Φ) ∧
    (∃ θ : BT.EnlargedBuilding → BH.EnlargedBuilding, IsAdmissibleEnlargedMap BT BH e θ) ∧
    ∃ (x : BT.EnlargedBuilding) (y₁ y₂ : BH.EnlargedBuilding)
      (θ₁ θ₂ : BT.EnlargedBuilding → BH.EnlargedBuilding),
      y₁ ≠ y₂ ∧ IsAdaptedPair BT BH e (𝟙 _) x y₁ ∧ IsAdaptedPair BT BH e (𝟙 _) x y₂ ∧
      IsAdmissibleEnlargedMap BT BH e θ₁ ∧ θ₁ x = y₁ ∧
      IsAdmissibleEnlargedMap BT BH e θ₂ ∧ θ₂ x = y₂ ∧
      ∀ w : CentralFactor H, θ₂ ≠ BH.centralTranslate w ∘ θ₁ := by
  have hsplit := he.1.1
  have : IsIso BT.i :=
    isIso_of_isMaximalSplitTorus_of_isSplitTorus hsplit BT.isMaximalSplitTorus
  have : Subsingleton BT.Apartment := BT.apartment.subsingleton_apartment_of_relativeRoots_eq_empty
    (BT.relativeRoots_eq_empty_of_isTorus hsplit.isTorus)
  have : Subsingleton BT.ReducedBuilding := BT.subsingleton_reducedBuilding_of_isTorus hsplit.isTorus
  have : Subsingleton (rationalCharacters H) := hsemisimple.subsingleton_rationalCharacters
  have : Subsingleton (CentralFactor H) := by
    change Subsingleton (rationalCharacters H →+ ℝ)
    exact ⟨fun f g => AddMonoidHom.ext fun χ => by rw [Subsingleton.elim χ 0, map_zero, map_zero]⟩
  let sourceIso : BT.S ≅ T := CommGroupScheme.isoOfGroupIso (asIso BT.i)
  obtain ⟨v, hv⟩ := hnonzero
  let v₀ := (cocharacterRealCongr sourceIso).symm v
  have hv₀ : v₀ ≠ 0 := by
    intro h
    apply hv
    simpa only [v₀, LinearEquiv.apply_symm_apply, map_zero] using
      congrArg (cocharacterRealCongr sourceIso) h
  have hAnn : rootAnnihilator BH.i = ⊥ :=
    rootAnnihilator_eq_bot_of_isSemisimple hsemisimple BH.isMaximalSplitTorus
  have translation_eq_zero {v : V BH.S} :
      (Submodule.Quotient.mk v : TranslationSpace BH.i) = 0 → v = 0 := by
    intro hv
    have hm := (Submodule.Quotient.mk_eq_zero (rootAnnihilator BH.i)).mp hv
    simpa [hAnn] using hm
  obtain ⟨a₀⟩ := (inferInstance : Nonempty BT.Apartment)
  refine ⟨?_, ?_⟩
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨k, ψ, hψ, f, _, hf⟩ := hΦ.apartment 1
    have hclosed : IsClosedSubgroup (CommGroupScheme.groupHom ψ ≫ BH.i ≫ (H.innerIso k).hom) := by
      rw [← hψ, innerIso_one_hom, Category.id_comp]
      exact (IsClosedSubgroup.of_iso (asIso BT.i)).comp he.1.2
    have : IsClosedImmersion (CommGroupScheme.groupHom ψ).hom.hom.left :=
      IsClosedSubgroup.of_comp (BH.isMaximalSplitTorus.1.2.comp_iso (H.innerIso k)) hclosed
    have hv := hf v₀ a₀
    rw [Subsingleton.elim ((Submodule.Quotient.mk v₀ : TranslationSpace BT.i) +ᵥ a₀) a₀] at hv
    have hz : (Submodule.Quotient.mk (cocharacterMapReal ψ v₀) : TranslationSpace BH.i) = 0 := by
      apply vadd_right_cancel (f a₀)
      rw [zero_vadd, ← hv]
    exact hv₀ (cocharacterMapReal_injective ψ ((translation_eq_zero hz).trans (map_zero _).symm))
  · obtain ⟨h, σ, hσ⟩ :=
      hcharts.exists_torusChart T e he
    change BH.i ≫ (H.innerIso h).hom = CommGroupScheme.groupHom σ.hom ≫ e at hσ
    have he_chart : e = CommGroupScheme.groupHom σ.inv ≫ BH.i ≫ (H.innerIso h).hom := by
      rw [hσ, ← Category.assoc]
      change e = CommGroupScheme.groupHom (σ.inv ≫ σ.hom) ≫ e
      rw [σ.inv_hom_id]
      exact (Category.id_comp e).symm
    let φ := sourceIso ≪≫ σ.symm
    have hchart (g : rationalPoints T.toGrp) : IsChartTorusMap BT BH e g h φ.hom := by
      unfold IsChartTorusMap
      rw [SplitExistence.innerIso_hom_eq_id_of_comm, Category.id_comp, he_chart, ← Category.assoc]
      rfl
    let r : T.toGrp ⟶ BH.centralizer.Z := CommGroupScheme.groupHom σ.inv ≫ BH.centralizer.s
    have hfactor (g : rationalPoints T.toGrp) : rationalPoints.map e g =
        h * rationalPoints.map BH.centralizer.j (rationalPoints.map r g) * h⁻¹ := by
      have he' : e = r ≫ BH.centralizer.j ≫ (H.innerIso h).hom := by
        dsimp only [r]
        rw [Category.assoc, ← Category.assoc BH.centralizer.s, BH.centralizer.comp_eq, ← he_chart]
      rw [he', rationalPoints.map_comp_apply, rationalPoints.map_comp_apply]
      exact (H.comp_innerIso_hom h _ _).trans (by rw [GroupScheme.constantPoint_self])
    have hchar : Function.Bijective (characterRestrict BT.i) :=
      CentralSurjectionImage.characterRestrict_bijective_of_iso (asIso BT.i)
    have : (characterRestrict BT.i).range.FiniteIndex := by
      rw [AddMonoidHom.range_eq_top.mpr hchar.surjective]
      infer_instance
    have hval : Function.Bijective (Cartan.restrictionEvaluation BT.i) :=
      Cartan.restrictionEvaluation_bijective BT.isMaximalSplitTorus.1.1 BT.i hchar.injective
    let E : V BT.S ≃ₗ[ℝ] CentralFactor T.toGrp :=
      (LinearEquiv.ofBijective _ hval).trans (CentralFactor.dualEquiv _).symm
    let ν (g : rationalPoints T.toGrp) : V BT.S := (centralizerTranslation BT.i hval g).toAdd
    have hE (v : V BT.S) : E v = (BT.enlargedTranslation v).2 := rfl
    have hsource (g : rationalPoints T.toGrp) (c : CentralFactor T.toGrp) : g • c = E (ν g) + c := by
      apply (CentralFactor.dualEquiv T.toGrp).injective
      apply AddMonoidHom.ext
      intro χ
      rw [CentralFactor.smul_apply, map_add, AddMonoidHom.add_apply, hE,
        BT.enlargedTranslation_snd, eval_centralizerTranslation]
      exact sub_eq_neg_add _ _
    have hν (g : rationalPoints T.toGrp) : cocharacterMapReal φ.hom (ν g) =
        (BH.translation (rationalPoints.map r g)).toAdd :=
      cocharacterMapReal_centralizerTranslation φ.hom BT.i r BH.centralizer.s
        (by
          dsimp only [r]
          rw [← Category.assoc]
          rfl)
        hval BH.centralizer.bijective g
    let L := BH.enlargedTranslation.comp (cocharacterMapReal φ.hom)
    have htarget (g : rationalPoints T.toGrp) (b : BH.EnlargedApartment) :
        rationalPoints.map e g • BH.enlargedTranslatedApartmentMap h b =
          BH.enlargedTranslatedApartmentMap h (L (ν g) +ᵥ b) := by
      simp only [enlargedTranslatedApartmentMap, hfactor, mul_smul, inv_smul_smul]
      apply congrArg (h • ·)
      apply Prod.ext
      · change rationalPoints.map BH.centralizer.j (rationalPoints.map r g) • BH.apartmentMap b.1 =
          BH.apartmentMap ((Submodule.Quotient.mk (cocharacterMapReal φ.hom (ν g)) :
            TranslationSpace BH.i) +ᵥ b.1)
        rw [hν, ← coe_centralizerToNormalizer BH.centralizer.isRepresentedBy,
          BH.normalizer_smul_apartmentMap, BH.isOmegaCompatible.smul_eq_vadd]
      · exact Subsingleton.elim _ _
    let x : BT.EnlargedBuilding := (BT.apartmentMap a₀, 0)
    let θ (b : BH.EnlargedApartment) (z : BT.EnlargedBuilding) : BH.EnlargedBuilding :=
      BH.enlargedChartTranslate h φ.hom b (E.symm z.2)
    have hθx (b : BH.EnlargedApartment) : θ b x = BH.enlargedTranslatedApartmentMap h b := by
      simp [θ, x, enlargedChartTranslate]
    have hchart_add (g : rationalPoints T.toGrp) (v : V BT.S) (c : CentralFactor T.toGrp) :
        E.symm (g • (E v + c)) = v + E.symm (g • c) := by
      rw [hsource, hsource, add_left_comm (E (ν g)), map_add, E.symm_apply_apply]
    have hadm (b : BH.EnlargedApartment) : IsAdmissibleEnlargedMap BT BH e (θ b) := by
      constructor
      · intro g z
        change BH.enlargedTranslatedApartmentMap h (L (E.symm (g • z.2)) +ᵥ b) = _
        change _ = rationalPoints.map e g • BH.enlargedTranslatedApartmentMap h (L (E.symm z.2) +ᵥ b)
        rw [htarget, hsource, map_add, E.symm_apply_apply, map_add, add_vadd]
      · intro g
        refine ⟨h, φ.hom, hchart g, fun z => L (E.symm (g • z.2)) +ᵥ b, fun _ => rfl, ?_⟩
        intro v z
        change L (E.symm (g • ((BT.enlargedTranslation v).2 + z.2))) +ᵥ b =
          L v +ᵥ (L (E.symm (g • z.2)) +ᵥ b)
        rw [← hE, hchart_add, map_add, add_vadd]
    have hshift (b : BH.EnlargedApartment) (g : rationalPoints T.toGrp) (a : BT.EnlargedApartment)
        (ha : BT.enlargedTranslatedApartmentMap g a = x) (v : V BT.S) :
        θ b (BT.enlargedTranslatedApartmentMap g (BT.enlargedTranslation v +ᵥ a)) =
          BH.enlargedChartTranslate h φ.hom b v := by
      have hc : g • a.2 = 0 := congrArg Prod.snd ha
      change BH.enlargedChartTranslate h φ.hom b
        (E.symm (g • ((BT.enlargedTranslation v).2 + a.2))) = _
      rw [← hE, hchart_add, hc, map_zero, add_zero]
    have hadapted (b : BH.EnlargedApartment) :
        IsAdaptedPair BT BH e (𝟙 T.toGrp) x (BH.enlargedTranslatedApartmentMap h b) := by
      constructor
      · refine ⟨h, σ.inv, ?_, ?_⟩
        · rw [Category.id_comp, he_chart]
        · rw [← BH.range_enlargedTranslatedApartmentMap]
          exact ⟨b, rfl⟩
      · intro g a ha
        refine ⟨h, φ.hom, b, rfl, hchart g, ?_, ?_, ?_⟩
        · intro n
          let k := g * (n : rationalPoints T.toGrp) * g⁻¹
          refine ⟨E.symm (k • x.2), ?_⟩
          rw [← hθx b, ← (hadm b).map_smul]
          rfl
        · intro n v w hvw
          rw [← hshift b g a ha v, ← hshift b g a ha w, ← (hadm b).map_smul]
          congr 1
          simp only [enlargedTranslatedApartmentMap, mul_smul, inv_smul_smul]
          rw [BT.normalizer_smul_enlargedApartmentMap, hvw]
        · intro v k hk
          have hk' := MulAction.mem_stabilizer_iff.mp hk
          change rationalPoints.map e k • BH.enlargedChartTranslate h φ.hom b v = _
          rw [← hshift b g a ha v, ← (hadm b).map_smul, hk']
    obtain ⟨b₀⟩ := (inferInstance : Nonempty BH.Apartment)
    let b₁ : BH.EnlargedApartment := (b₀, 0)
    let b₂ : BH.EnlargedApartment := L v₀ +ᵥ b₁
    have hne : (BH.enlargedTranslatedApartmentMap h b₁).1 ≠
        (BH.enlargedTranslatedApartmentMap h b₂).1 := by
      intro heq
      have hinj := BH.translatedApartmentMap_injective
        (BH.apartment.apartmentMap_injective BH.isConnectedReductive BH.isMaximalSplitTorus) h
      have hb : b₁.1 = b₂.1 := hinj heq
      have hv : (Submodule.Quotient.mk (cocharacterMapReal φ.hom v₀) : TranslationSpace BH.i) = 0 := by
        apply vadd_right_cancel b₀
        rw [zero_vadd]
        exact hb.symm
      exact hv₀ ((cocharacterRealCongr φ).injective ((translation_eq_zero hv).trans (map_zero _).symm))
    refine ⟨⟨θ b₁, hadm b₁⟩, x, _, _, θ b₁, θ b₂, fun heq => hne (congrArg Prod.fst heq),
      hadapted b₁, hadapted b₂, hadm b₁, hθx b₁, hadm b₂, hθx b₂, ?_⟩
    intro w hw
    apply hne
    have heq := congrArg (fun f => (f x).1) hw
    simpa only [Function.comp_apply, hθx, centralTranslate] using heq.symm


/-- The diagonal split torus of `SL₂` has no reduced admissible map, and choosing two distinct
origins in its apartment gives enlarged admissible maps through adapted pairs. -/
theorem specialLinearDiagonalTorusExample : SpecialLinearDiagonalTorusExampleStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _
  let I := ULift.{u} (SpecialLinear.OffPivot (0 : Fin 2))
  let T := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I
  let H := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  let : IsAffineHom T.toGrp.X.hom := isAffineHom_splitTorus_spec _ I
  intro hT hH
  let e : T.toGrp ⟶ H := SpecialLinear.diagonalTorus (0 : Fin 2) (CommRingCat.of F)
  have he : IsMaximalSplitTorus e :=
    (SpecialLinear.isMaximalTorus_diagonalTorus (0 : Fin 2) F).isMaximalSplitTorus
      (isSplitTorus_splitTorus I)
  have hsemisimple : IsSemisimple H := (SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple
  have hcharts := (h𝔅 F H hH).existenceOfBuilding.building.torusApartmentCorrespondence
  apply splitTorusInSemisimpleBuilding (𝔅.buildingData F T.toGrp hT) (𝔅.buildingData F H hH)
    e he hsemisimple hcharts
  let coords := splitCocharacterCoordinates F I
  refine ⟨coords.symm (fun _ => 1), ?_⟩
  intro hv
  let j : I := ⟨⟨1, by decide⟩⟩
  have h := congrArg (fun v => coords v j) hv
  simp at h

end Langlands.Geometry.Building
