import Langlands.Geometry.Building.Admissible.DescentCentralComparison
import Langlands.Geometry.Building.Admissible.AdaptedEmbeddingProof
import Langlands.Geometry.Building.Admissible.IsomorphismProof
import Langlands.Geometry.Building.TameDescent.FixedPointApartmentDescent

/-!
# Descent of the apartment formula for enlarged maps

Let `F` be a nonarchimedean local field and `K = F^ur`. This file turns a coefficient-fixed
admissible map `θ` of enlarged buildings over `K` into an admissible map over `F`.
`exists_descendedMap` constructs an equivariant map `Φ` over `F` from `θ` and the embeddings of
the reduced buildings over `F` into those over `K`. `enlargedApartmentDescent` proves that such a
`Φ` satisfies the apartment clause of KP Definition 14.0.1. It uses UR 2–UR 3 for the identity
chart of the source, local apartments for unit-fixed split tori in the target, and the
lattice-translation argument of `mem_of_latticeTranslate_of_segment`.
`ValuationBuildingData.isAdmissibleEnlargedMap_of_chartTranslate` reduces admissibility over `F`
to the formula on one chart.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-! ### Restriction of characters along conjugated tori -/

section Restriction

variable {k : Type u} [Field k] {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Characters are invariant under conjugation, so restricting them along
`φ ≫ j ≫ inn(h)` and evaluating at `w` is restricting along `j` and evaluating at `φ_* w`. -/
theorem restrictionEvaluation_eq_of_comp_eq (φ : S ⟶ T) (j : T.toGrp ⟶ G) (s : S.toGrp ⟶ G)
    (h : rationalPoints G) (hs : s = CommGroupScheme.groupHom φ ≫ j ≫ (G.innerIso h).hom)
    (w : V S) :
    BruhatTits.Cartan.restrictionEvaluation s w =
      BruhatTits.Cartan.restrictionEvaluation j (cocharacterMapReal φ w) := by
  subst hs
  refine AddMonoidHom.ext fun χ => ?_
  rw [BruhatTits.Cartan.restrictionEvaluation_apply,
    BruhatTits.Cartan.restrictionEvaluation_apply, eval_cocharacterMapReal]
  have hχ : BruhatTits.Cartan.characterRestriction
      (CommGroupScheme.groupHom φ ≫ j ≫ (G.innerIso h).hom) χ =
      φ ≫ BruhatTits.Cartan.characterRestriction j χ := by
    change Additive.ofMul ((CommGroupScheme.groupHom φ ≫ j ≫ (G.innerIso h).hom) ≫ χ.toMul) =
      Additive.ofMul (CommGroupScheme.groupHom φ ≫ j ≫ χ.toMul)
    simp only [Category.assoc, DominantMultiple.innerIso_hom_comp_character]
  rw [hχ]

end Restriction

/-! ### Charts over the local field -/

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {B' : ValuationBuildingData H} {f : G ⟶ H}

omit [IsAffineHom G.X.hom] in
/-- The action of `g` on the central factor adds a vector, so it commutes past sums. -/
theorem centralFactor_smul_add_left (g : rationalPoints G) (c d : CentralFactor G) :
    g • (c + d) = c + g • d := by
  change c + d + _ = c + (d + _)
  exact add_assoc _ _ _

/-- Translating the source chart by `k ∈ G(F)` translates the target chart by `f(k)`. -/
theorem IsChartTorusMap.mul_chart {g : rationalPoints G} {h : rationalPoints H}
    {φ : B.S ⟶ B'.S} (hc : IsChartTorusMap B B' f g h φ) (k : rationalPoints G) :
    IsChartTorusMap B B' f (k * g) (rationalPoints.map f k * h) φ := by
  unfold IsChartTorusMap at hc ⊢
  rw [innerIso_mul_hom, innerIso_mul_hom, Category.assoc, innerIso_hom_comp f k,
    reassoc_of% hc]
  rfl

/-- The point `c(ϖ)` of the maximal split torus translates the enlarged base apartment by
`(-1) ⊗ c`. -/
theorem latticeSection_smul_enlargedApartmentMap (ν : cocharacterLattice B.S)
    (z : B.EnlargedApartment) :
    rationalPoints.map B.i
        (CocharacterUniformizer.latticeSection F B.S (Multiplicative.ofAdd ν)) •
      B.enlargedApartmentMap z =
    B.enlargedApartmentMap (B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν) +ᵥ z) := by
  let s := CocharacterUniformizer.latticeSection F B.S (Multiplicative.ofAdd ν)
  have hu : localFieldOrder F (SplitTorusValuation.uniformizerUnit F) = 1 := by
    simp [localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]
  have ht := (IntegerValuationBuildingData.ofLocal B).translation_cocharacterCentralizerPoint
    ν (SplitTorusValuation.uniformizerUnit F)
  rw [IntegerValuationBuildingData.ofLocal_translation, IntegerValuation.order_normalized, hu] at ht
  change (B.translation (rationalPoints.map B.centralizer.s s)).toAdd = (-1 : ℝ) ⊗ₜ[ℤ] ν at ht
  apply Prod.ext
  · change rationalPoints.map B.i s • B.apartmentMap z.1 =
      B.apartmentMap ((B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν)).1 +ᵥ z.1)
    have hp : rationalPoints.map B.i s =
        rationalPoints.map B.centralizer.j (rationalPoints.map B.centralizer.s s) := by
      rw [← rationalPoints.map_comp_apply, B.centralizer.comp_eq]
    rw [hp, B.centralizer_smul_apartmentMap, ht, B.enlargedTranslation_fst]
  · change rationalPoints.map B.i s • z.2 = (B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν)).2 + z.2
    apply (CentralFactor.dualEquiv G).injective
    apply AddMonoidHom.ext
    intro χ
    have hc : (rationalCharacters.equivCharacterLattice B.S).symm
        (BruhatTits.Cartan.characterRestriction B.i χ) = characterRestrict B.i χ := by
      simp [BruhatTits.Cartan.characterRestriction]
    rw [CentralFactor.smul_apply, ← Plancherel.rationalCharacterValuation_characterRestrict B.i,
      ← hc, CocharacterUniformizer.rationalCharacterValuation_latticeSection, map_add,
      AddMonoidHom.add_apply, B.enlargedTranslation_snd, eval_tmul]
    ring

/-- **Enlarged admissibility from one chart.** An `f`-equivariant map of enlarged buildings
which on the base enlarged apartment is the translate `v ↦ h · (φ_* v + y₀)` of a point,
for a chart-torus map `φ` at `g = 1`, is `f`-admissible: on the chart `g · Ã(S)` take
`f(g) h` and the same `φ`. The translation space of the enlarged apartment is the full real
cocharacter space. -/
theorem isAdmissibleEnlargedMap_of_chartTranslate
    (hbij : Function.Bijective B.enlargedTranslation)
    {Φ : B.EnlargedBuilding → B'.EnlargedBuilding}
    (hsmul : ∀ (g : rationalPoints G) (y : B.EnlargedBuilding),
      Φ (g • y) = rationalPoints.map f g • Φ y)
    {h : rationalPoints H} {φ : B.S ⟶ B'.S} (hφ : IsChartTorusMap B B' f 1 h φ)
    (x₀ : B.EnlargedApartment) (y₀ : B'.EnlargedApartment)
    (hΦ : ∀ v : V B.S, Φ (B.enlargedApartmentMap (B.enlargedTranslation v +ᵥ x₀)) =
      B'.enlargedChartTranslate h φ y₀ v) :
    IsAdmissibleEnlargedMap B B' f Φ where
  map_smul := hsmul
  apartment g := by
    let L := LinearEquiv.ofBijective B.enlargedTranslation hbij
    let a : B.EnlargedApartment → B'.EnlargedApartment := fun x =>
      B'.enlargedTranslation (cocharacterMapReal φ (L.symm (x -ᵥ x₀))) +ᵥ y₀
    have hx (x : B.EnlargedApartment) :
        B.enlargedTranslation (L.symm (x -ᵥ x₀)) +ᵥ x₀ = x := by
      have hL : B.enlargedTranslation (L.symm (x -ᵥ x₀)) = x -ᵥ x₀ :=
        L.apply_symm_apply (x -ᵥ x₀)
      rw [hL, vsub_vadd]
    have hg : IsChartTorusMap B B' f g (rationalPoints.map f g * h) φ := by
      simpa only [mul_one] using hφ.mul_chart g
    refine ⟨rationalPoints.map f g * h, φ, hg, a, ?_, ?_⟩
    · intro x
      change Φ (g • B.enlargedApartmentMap x) =
        (rationalPoints.map f g * h) • B'.enlargedApartmentMap (a x)
      rw [hsmul, mul_smul]
      congr 1
      conv_lhs => rw [← hx x]
      rw [hΦ]
      rfl
    · intro v x
      change B'.enlargedTranslation
          (cocharacterMapReal φ (L.symm ((B.enlargedTranslation v +ᵥ x) -ᵥ x₀))) +ᵥ y₀ =
        B'.enlargedTranslation (cocharacterMapReal φ v) +ᵥ
          (B'.enlargedTranslation (cocharacterMapReal φ (L.symm (x -ᵥ x₀))) +ᵥ y₀)
      have hv : L.symm (B.enlargedTranslation v + (x -ᵥ x₀)) = v + L.symm (x -ᵥ x₀) := by
        rw [map_add]
        exact congrArg (· + L.symm (x -ᵥ x₀)) (L.symm_apply_apply v)
      rw [vadd_vsub_assoc, hv, map_add, map_add, add_vadd]

end ValuationBuildingData

/-! ### Descent of the apartment formula -/

section Descent

private instance descentApartmentAffineHom {k : Type u} [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged k (inertiaFixedField k) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap k (inertiaFixedField k)))
  infer_instance

set_option maxHeartbeats 4000000 in
/-- **Descent of the enlarged apartment formula.** Let `θ` be an admissible map of enlarged
buildings over `K = F^ur` for the base change of `φ : G ⟶ H`, and let `Φ` be an `f`-equivariant
map of enlarged buildings over `F` whose reduced component lifts to the reduced component of
`θ` along the embeddings `e_G`, `e_H` (on central factors through a linear map `ext` compatible
with base change of cocharacters) and whose central component is `centralFactorMap φ`. Then
`Φ` is `φ`-admissible. -/
theorem enlargedApartmentDescent (𝔅 : KPBuildingAssignment.{u}) (hValid : 𝔅.IsValid)
    {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (φ : G ⟶ H) (hMono : Mono φ.hom.hom.left)
    (BG : MaximalUnramified.BuildingData k (baseChanged k (inertiaFixedField k) G))
    (BH : MaximalUnramified.BuildingData k (baseChanged k (inertiaFixedField k) H))
    (ΓG : MaximalUnramified.SemilinearApartmentData (G := G) BG)
    (ΓH : MaximalUnramified.SemilinearApartmentData (G := H) BH)
    (eG : 𝔅.building k G hG → BG.ReducedBuilding)
    (eH : 𝔅.building k H hH → BH.ReducedBuilding) (heH : Function.Injective eH)
    (hApartG : (𝔅.datum k G hG).HasUnramifiedApartmentComparison BG ΓG eG)
    (hApartH : (𝔅.datum k H hH).HasUnramifiedApartmentComparison BH ΓH eH)
    (EH : UnramifiedZeroDatum k (baseChanged k (inertiaFixedField k) H))
    (hModelH : (𝔅.datum k H hH).HasUnramifiedModelComparison BH eH EH)
    {θ : BG.EnlargedBuilding → BH.EnlargedBuilding}
    (hθ : IntegerValuationBuildingData.IsAdmissibleEnlargedMap BG BH
      ((GroupScheme.baseChange (algebraBaseMap k (inertiaFixedField k))).map φ) θ)
    (ext : CentralFactor G →ₗ[ℝ] IntegerValuationBuildingData.EnlargedCentral
      (MaximalUnramified.valuation k) (baseChanged k (inertiaFixedField k) G))
    (hext : ∀ v : V (𝔅.buildingData k G hG).S,
      ext ((𝔅.buildingData k G hG).enlargedTranslation v).2 =
        (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).symm
          (BruhatTits.Cartan.restrictionEvaluation
            (UnramifiedCentral.torusBaseChange (𝔅.buildingData k G hG).i)
            (splitCocharacterBaseChange (K := inertiaFixedField k) (𝔅.buildingData k G hG).S
              (𝔅.buildingData k G hG).isMaximalSplitTorus.isSplitSubtorus.1 v)))
    {Φ : (𝔅.buildingData k G hG).EnlargedBuilding → (𝔅.buildingData k H hH).EnlargedBuilding}
    (hΦsmul : ∀ (g : rationalPoints G) (y : (𝔅.buildingData k G hG).EnlargedBuilding),
      Φ (g • y) = rationalPoints.map φ g • Φ y)
    (hΦ1 : ∀ z, eH (Φ z).1 = (θ (eG z.1, ext z.2)).1)
    (hΦ2 : ∀ z, (Φ z).2 = ValuationBuildingData.centralFactorMap φ z.2) :
    ValuationBuildingData.IsAdmissibleEnlargedMap (𝔅.buildingData k G hG)
      (𝔅.buildingData k H hH) φ Φ := by
  let K := inertiaFixedField k
  let BGl := 𝔅.buildingData k G hG
  let BHl := 𝔅.buildingData k H hH
  -- A reference point of the local apartment of `G`.
  obtain ⟨x₀⟩ : Nonempty BGl.Apartment := inferInstance
  let x₀' : BGl.EnlargedApartment := (x₀, 0)
  let pt : V BGl.S → BGl.EnlargedBuilding := fun v =>
    BGl.enlargedApartmentMap (BGl.enlargedTranslation v +ᵥ x₀')
  have hpt (v : V BGl.S) :
      pt v = BGl.enlargedApartmentMap (BGl.enlargedTranslation v +ᵥ x₀') := rfl
  -- UR 2 for `G` on its identity chart.
  obtain ⟨⟨T, iT, fT, hT⟩, hURG⟩ := hApartG 1
  obtain ⟨hK, tG, aG, hKcomm, -, haG, -, hlinG, -⟩ := hURG T iT fT hT
  have haG' : ∀ x, eG (BGl.apartmentMap x) = BG.translatedApartmentMap hK (aG x) := by
    intro x
    rw [← haG x]
    change eG (BGl.apartmentMap x) = eG ((1 : rationalPoints G) • BGl.apartmentMap x)
    rw [one_smul]
  -- The upper apartment formula on the corresponding upper chart.
  obtain ⟨hHK, fK, hfK, aK, haK, havK⟩ := hθ.apartment hK
  let fKG : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj BGl.S ⟶ BG.S :=
    (CommGroupScheme.baseChange (algebraBaseMap k K)).map fT ≫ tG.inv
  have h1 : BGl.i = CommGroupScheme.groupHom fT ≫ iT := by
    rw [hT.2.2.1, innerIso_one_hom, Category.comp_id]
  have h2 : (GroupScheme.baseChange (baseMap k K)).map iT =
      CommGroupScheme.groupHom tG.inv ≫ BG.i ≫ ((baseChanged k K G).innerIso hK).hom := by
    have hc : CommGroupScheme.groupHom tG.inv ≫ CommGroupScheme.groupHom tG.hom =
        𝟙 _ := congrArg CommGroupScheme.groupHom tG.inv_hom_id
    have hK' : BG.i ≫ ((baseChanged k K G).innerIso hK).hom =
        CommGroupScheme.groupHom tG.hom ≫ (GroupScheme.baseChange (baseMap k K)).map iT :=
      hKcomm
    rw [hK', ← Category.assoc, hc, Category.id_comp]
  -- The base change of `S → G` factors through the torus of the upper chart of `G`.
  have hsrcG : UnramifiedCentral.torusBaseChange BGl.i =
      CommGroupScheme.groupHom fKG ≫ BG.i ≫ ((baseChanged k K G).innerIso hK).hom := by
    change (GroupScheme.baseChange (baseMap k K)).map BGl.i = _
    rw [h1, Functor.map_comp, h2]
    rfl
  -- The base change of `S → G → H` factors through the torus of the upper chart of `H`.
  have hsrc : (GroupScheme.baseChange (baseMap k K)).map (BGl.i ≫ φ) =
      ((GroupScheme.baseChange (baseMap k K)).map (CommGroupScheme.groupHom fT) ≫
        CommGroupScheme.groupHom tG.inv ≫ CommGroupScheme.groupHom fK) ≫ BH.i ≫
          ((baseChanged k K H).innerIso hHK).hom := by
    have hfK' : CommGroupScheme.groupHom fK ≫ BH.i ≫ ((baseChanged k K H).innerIso hHK).hom =
        BG.i ≫ ((baseChanged k K G).innerIso hK).hom ≫
          (GroupScheme.baseChange (baseMap k K)).map φ := hfK.symm
    rw [Functor.map_comp, h1, Functor.map_comp, h2]
    simp only [Category.assoc]
    rw [hfK']
  -- The real cocharacter map `V(S) → V(S_K) → V(S_G)` of the upper chart of `G`.
  let Λ : V BGl.S →ₗ[ℝ] V BG.S := (cocharacterMapReal fKG).comp
    (splitCocharacterBaseChange (K := K) BGl.S
      BGl.isMaximalSplitTorus.isSplitSubtorus.1).toLinearMap
  -- The upper chart coordinates of the points `pt v`.
  let α : V BGl.S → BG.EnlargedApartment := fun v =>
    (aG ((Submodule.Quotient.mk v : TranslationSpace BGl.i) +ᵥ x₀),
      hK⁻¹ • ext (BGl.enlargedTranslation v).2)
  have hα (v : V BGl.S) : α v = BG.enlargedTranslation (Λ v) +ᵥ α 0 := by
    apply Prod.ext
    · change aG ((Submodule.Quotient.mk v : TranslationSpace BGl.i) +ᵥ x₀) =
        (Submodule.Quotient.mk (Λ v) : TranslationSpace BG.i) +ᵥ
          aG ((Submodule.Quotient.mk 0 : TranslationSpace BGl.i) +ᵥ x₀)
      rw [Submodule.Quotient.mk_zero, zero_vadd, aG.map_vadd]
      congr 1
      exact LinearMap.congr_fun hlinG v
    · change hK⁻¹ • ext (BGl.enlargedTranslation v).2 =
        (BG.enlargedTranslation (Λ v)).2 + hK⁻¹ • ext (BGl.enlargedTranslation 0).2
      have hc : ext (BGl.enlargedTranslation v).2 =
          (BG.enlargedTranslation (Λ v)).2 + ext (BGl.enlargedTranslation 0).2 := by
        rw [map_zero, Prod.snd_zero, map_zero, add_zero, hext]
        change _ = (IntegerValuationBuildingData.EnlargedCentral.equiv _ _).symm
          (BruhatTits.Cartan.restrictionEvaluation BG.i (Λ v))
        rw [restrictionEvaluation_eq_of_comp_eq fKG BG.i _ hK hsrcG]
        rfl
      rw [hc]
      change (_ + _) - _ = _ + (_ - _)
      abel
  -- The reduced upper coordinates of the images form an affine map of `V(S)`.
  let β : V BGl.S →ᵃ[ℝ] BH.Apartment :=
    (AffineEquiv.vaddConst ℝ (aK (α 0)).1).toAffineMap.comp
      ((rootAnnihilator BH.i).mkQ.comp ((cocharacterMapReal fK).comp Λ)).toAffineMap
  have hβ (v : V BGl.S) : (aK (α v)).1 = β v := by
    rw [hα v, havK]
    rfl
  have hθv (v : V BGl.S) : eH (Φ (pt v)).1 = BH.translatedApartmentMap hHK (β v) := by
    rw [hΦ1]
    have hpair : ((eG (pt v).1, ext (pt v).2) : BG.EnlargedBuilding) =
        BG.enlargedTranslatedApartmentMap hK (α v) := by
      apply Prod.ext
      · exact haG' _
      · change ext ((BGl.enlargedTranslation v).2 + 0) =
          hK • hK⁻¹ • ext (BGl.enlargedTranslation v).2
        rw [add_zero, smul_inv_smul]
    rw [hpair, haK, ← hβ]
    rfl
  -- The unramified units of the image of `S` fix the image of the reference point.
  have hfixed : IsFixedByUnramifiedTorusUnits k (BGl.i ≫ φ) (eH (Φ (pt 0)).1) := by
    rw [hθv]
    exact isFixedByUnramifiedTorusUnits_translatedApartmentMap BH (BGl.i ≫ φ) _ hHK hsrc _
  -- The image of `S` is a closed split subtorus of `H`.
  have hsplit : IsSplitSubtorus (BGl.i ≫ φ) := by
    refine ⟨BGl.isMaximalSplitTorus.isSplitSubtorus.1, ?_⟩
    let : Mono (BGl.i ≫ φ).hom.hom.left := by
      let : Mono BGl.i.hom.hom.left := mono_of_isMaximalSplitTorus BGl.isMaximalSplitTorus
      let : Mono φ.hom.hom.left := hMono
      change Mono (BGl.i.hom.hom.left ≫ φ.hom.hom.left)
      exact mono_comp _ _
    let : Mono (BGl.i ≫ φ).hom.hom := Over.mono_of_mono_left _
    let : Smooth H.X.hom := hH.smooth
    exact IsSplitTorus.isClosedSubgroup_of_mono BGl.isMaximalSplitTorus.isSplitSubtorus.1
      (BGl.i ≫ φ)
  -- A local chart of `H` through that point whose torus contains the image of `S`.
  obtain ⟨h, f, w₀, hf, hw₀⟩ := (𝔅.datum k H hH).exists_apartment_of_unitFixed_splitTorus
    (hValid k H hH).bruhatTitsGroupSchemes BH eH EH hModelH (BGl.i ≫ φ) hsplit
    (Φ (pt 0)).1 hfixed
  -- UR 2 for `H` on that chart.
  obtain ⟨⟨TH, iTH, fTH, hTH⟩, hURH⟩ := hApartH h
  obtain ⟨hK', tH, aH, -, -, haH, -, -, -⟩ := hURH TH iTH fTH hTH
  let qA : V BGl.S →ᵃ[ℝ] BHl.Apartment :=
    (AffineEquiv.vaddConst ℝ w₀).toAffineMap.comp
      ((rootAnnihilator BHl.i).mkQ.comp (cocharacterMapReal f)).toAffineMap
  let E : Set (V BGl.S) := {v | (Φ (pt v)).1 = BHl.chartTranslate h f w₀ v}
  have hchart : ValuationBuildingData.IsChartTorusMap BGl BHl φ 1 h f := by
    unfold ValuationBuildingData.IsChartTorusMap
    rw [innerIso_one_hom, Category.id_comp, hf]
  have h0 : (0 : V BGl.S) ∈ E := by
    change (Φ (pt 0)).1 = BHl.chartTranslate h f w₀ 0
    rw [ValuationBuildingData.chartTranslate_zero]
    exact hw₀.symm
  have hlat : ∀ v ∈ E, ∀ c : cocharacterLattice BGl.S, v + (-1 : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c
    change (Φ (pt v)).1 = BHl.chartTranslate h f w₀ v at hv
    change (Φ (pt (v + (-1 : ℝ) ⊗ₜ[ℤ] c))).1 =
      BHl.chartTranslate h f w₀ (v + (-1 : ℝ) ⊗ₜ[ℤ] c)
    rw [← hchart.latticeSection_smul_chartTranslate c w₀ v, ← hv]
    change _ = (rationalPoints.map φ (rationalPoints.map BGl.i
      (CocharacterUniformizer.latticeSection k BGl.S (Multiplicative.ofAdd c))) • Φ (pt v)).1
    rw [← hΦsmul, hpt, hpt, ValuationBuildingData.latticeSection_smul_enlargedApartmentMap,
      vadd_vadd, ← map_add, add_comm]
  have hE (v : V BGl.S) : v ∈ E ↔
      (hK'⁻¹ * hHK) • BH.apartmentMap (β v) = BH.apartmentMap (aH (qA v)) := by
    have hr : eH (BHl.chartTranslate h f w₀ v) = BH.translatedApartmentMap hK' (aH (qA v)) :=
      haH (qA v)
    change (Φ (pt v)).1 = BHl.chartTranslate h f w₀ v ↔ _
    rw [← heH.eq_iff, hθv, hr]
    change hHK • BH.apartmentMap _ = hK' • BH.apartmentMap _ ↔ _
    rw [mul_smul, inv_smul_eq_iff]
  have hconv : ∀ v ∈ E, ∀ w ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → v + t • (w - v) ∈ E := by
    intro v hv w hw t ht0 ht1
    have hl : v + t • (w - v) = AffineMap.lineMap v w t := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    rw [hl, hE]
    rw [hE] at hv hw
    have hα' : β (AffineMap.lineMap v w t) = AffineMap.lineMap (β v) (β w) t :=
      β.apply_lineMap v w t
    have hβ' : aH (qA (AffineMap.lineMap v w t)) =
        AffineMap.lineMap (aH (qA v)) (aH (qA w)) t :=
      (aH.comp qA).apply_lineMap v w t
    have key := BH.apartment.smul_apartmentMap_lineMap_of_two_eq BH.isConnectedReductive
      BH.isMaximalSplitTorus _ _ _ _ _ hv hw ht0 ht1
    rw [hα', hβ']
    exact key
  have hall (v : V BGl.S) : (Φ (pt v)).1 = BHl.chartTranslate h f w₀ v :=
    mem_of_latticeTranslate_of_segment h0 hlat hconv v
  -- Assemble with the one-chart criterion; the central component is automatic.
  refine ValuationBuildingData.isAdmissibleEnlargedMap_of_chartTranslate
    (BGl.enlargedTranslation_bijective (hValid k G hG).affineStructure) hΦsmul hchart x₀'
    (w₀, h⁻¹ • 0) fun v => ?_
  apply Prod.ext
  · exact hall v
  · rw [hΦ2]
    change ValuationBuildingData.centralFactorMap φ ((BGl.enlargedTranslation v).2 + 0) =
      h • ((BHl.enlargedTranslation (cocharacterMapReal f v)).2 + h⁻¹ • 0)
    rw [add_zero, ValuationBuildingData.centralFactor_smul_add_left, smul_inv_smul, add_zero,
      hchart.enlargedTranslation_snd]

/-- **The descended map.** Let `θ` be an equivariant map of enlarged buildings over
`K = F^ur` fixed by coefficient conjugation, and let `e_G`, `e_H` be equivariant embeddings of
the reduced buildings over `F` into those over `K`, with the image of `e_G` fixed by the
coefficient action and every fixed point of `B(H_K)` in the image of `e_H`. Let `ext` be an
equivariant map of central factors with Galois-fixed values. Then there is an equivariant map
`Φ` of enlarged buildings over `F` whose reduced component lifts to `θ(e_G(·), ext(·))` and
whose central component is `centralFactorMap φ`. -/
theorem exists_descendedMap {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {BG : IntegerValuationBuildingData (MaximalUnramified.valuation k)
      (baseChanged k (inertiaFixedField k) G)}
    {BH : IntegerValuationBuildingData (MaximalUnramified.valuation k)
      (baseChanged k (inertiaFixedField k) H)}
    (ΓG : CoefficientConjugation (k := k) BG) (ΓH : CoefficientConjugation (k := k) BH)
    {BGl : ValuationBuildingData G} {BHl : ValuationBuildingData H} (φ : G ⟶ H)
    {θ : BG.EnlargedBuilding → BH.EnlargedBuilding}
    (hθ : ∀ (g : rationalPoints (baseChanged k (inertiaFixedField k) G)) x,
      θ (g • x) = rationalPoints.map
        ((GroupScheme.baseChange (algebraBaseMap k (inertiaFixedField k))).map φ) g • θ x)
    (hfix : ∀ σ, CoefficientConjugation.conj ΓG ΓH σ θ = θ)
    (eG : BGl.ReducedBuilding → BG.ReducedBuilding)
    (heG : ∀ x σ, ΓG.reduced σ (eG x) = eG x)
    (hEqG : ∀ (g : rationalPoints G) x,
      eG (g • x) = rationalExtend k (inertiaFixedField k) G g • eG x)
    (eH : BHl.ReducedBuilding → BH.ReducedBuilding) (heH : Function.Injective eH)
    (hEqH : ∀ (g : rationalPoints H) x,
      eH (g • x) = rationalExtend k (inertiaFixedField k) H g • eH x)
    (hrange : ∀ y, (∀ σ, ΓH.reduced σ y = y) → y ∈ Set.range eH)
    (ext : CentralFactor G →ₗ[ℝ] IntegerValuationBuildingData.EnlargedCentral
      (MaximalUnramified.valuation k) (baseChanged k (inertiaFixedField k) G))
    (hextσ : ∀ σ c, centralGaloisMap k (inertiaFixedField k) G
      (MaximalUnramified.valuation k) σ (ext c) = ext c)
    (hext_smul : ∀ (g : rationalPoints G) c,
      ext (g • c) = rationalExtend k (inertiaFixedField k) G g • ext c) :
    ∃ Φ : BGl.EnlargedBuilding → BHl.EnlargedBuilding,
      (∀ (g : rationalPoints G) y, Φ (g • y) = rationalPoints.map φ g • Φ y) ∧
      (∀ z, eH (Φ z).1 = (θ (eG z.1, ext z.2)).1) ∧
      (∀ z, (Φ z).2 = ValuationBuildingData.centralFactorMap φ z.2) := by
  classical
  have : Nonempty BHl.ReducedBuilding := ⟨BHl.apartmentMap (Classical.arbitrary _)⟩
  -- The reduced image of a coefficient-fixed point is coefficient-fixed.
  have hfixpt (x : BG.EnlargedBuilding) (hx : ∀ σ, ΓG.enlarged σ x = x) (σ) :
      ΓH.reduced σ (θ x).1 = (θ x).1 := by
    have h := congrFun (hfix σ) x
    unfold CoefficientConjugation.conj at h
    rw [hx σ⁻¹] at h
    exact congrArg Prod.fst h
  have hmem (z : BGl.EnlargedBuilding) : (θ (eG z.1, ext z.2)).1 ∈ Set.range eH :=
    hrange _ (hfixpt _ fun σ => Prod.ext (heG z.1 σ) (hextσ σ z.2))
  let Φ : BGl.EnlargedBuilding → BHl.EnlargedBuilding := fun z =>
    (Function.invFun eH (θ (eG z.1, ext z.2)).1, ValuationBuildingData.centralFactorMap φ z.2)
  have hΦ1 (z : BGl.EnlargedBuilding) : eH (Φ z).1 = (θ (eG z.1, ext z.2)).1 :=
    Function.invFun_eq (hmem z)
  refine ⟨Φ, fun g y => ?_, hΦ1, fun z => rfl⟩
  apply Prod.ext
  · apply heH
    change eH (Φ (g • y)).1 = eH (rationalPoints.map φ g • (Φ y).1)
    have hpair : ((eG (g • y).1, ext (g • y).2) : BG.EnlargedBuilding) =
        rationalExtend k (inertiaFixedField k) G g • (eG y.1, ext y.2) :=
      Prod.ext (hEqG g y.1) (hext_smul g y.2)
    rw [hΦ1, hEqH, hΦ1, hpair, hθ, GaloisPointComparison.rationalExtend_map]
    rfl
  · exact ValuationBuildingData.centralFactorMap_smul φ g y.2

end Descent

end Langlands.Geometry.Building
