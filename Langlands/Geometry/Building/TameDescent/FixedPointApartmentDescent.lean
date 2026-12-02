import Langlands.Geometry.Building.TameDescent.FiniteGroupLocalBuildingReduction
import Langlands.Geometry.Building.TameDescent.LocalFixedPointTorusApartment
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation
import Langlands.Geometry.Building.GenericApartmentInjection
import Langlands.Geometry.Building.TorusUnitApartmentFixation
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.GroupScheme.Torus.RelativeMonomorphismClosedImmersion
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy

/-! # Descent of the apartment formula for the fixed-point map -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- A subset of `ℝ ⊗ L` that contains `0`, is stable under the translations by `(-1) ⊗ c`
for `c ∈ L`, and contains the segment between any two of its points is everything. -/
theorem mem_of_latticeTranslate_of_segment {L : Type*} [AddCommGroup L]
    {E : Set (ℝ ⊗[ℤ] L)} (h0 : (0 : ℝ ⊗[ℤ] L) ∈ E)
    (hlat : ∀ v ∈ E, ∀ c : L, v + (-1 : ℝ) ⊗ₜ[ℤ] c ∈ E)
    (hconv : ∀ v ∈ E, ∀ w ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → v + t • (w - v) ∈ E)
    (x : ℝ ⊗[ℤ] L) : x ∈ E := by
  have hlat' : ∀ v ∈ E, ∀ c : L, v + (1 : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c
    have hc : (-1 : ℝ) ⊗ₜ[ℤ] (-c) = (1 : ℝ) ⊗ₜ[ℤ] c := by
      rw [tmul_neg, neg_tmul, neg_neg]
    rw [← hc]
    exact hlat v hv (-c)
  have hint : ∀ v ∈ E, ∀ (c : L) (k : ℤ), v + (k : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c k
    have hk : (k : ℝ) ⊗ₜ[ℤ] c = (1 : ℝ) ⊗ₜ[ℤ] (k • c) := by
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    rw [hk]
    exact hlat' v hv _
  have hreal : ∀ v ∈ E, ∀ (c : L) (r : ℝ), v + r ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c r
    have h0' := hint v hv c ⌊r⌋
    have h1' := hint v hv c (⌊r⌋ + 1)
    have hc := hconv _ h0' _ h1' (r - ⌊r⌋) (sub_nonneg.2 (Int.floor_le r))
      (by linarith [Int.lt_floor_add_one r])
    convert hc using 1
    rw [add_sub_add_left_eq_sub, ← sub_tmul, Int.cast_add, Int.cast_one, add_sub_cancel_left,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, add_assoc, ← add_tmul, add_sub_cancel]
  have hall : ∀ x : ℝ ⊗[ℤ] L, ∀ v ∈ E, v + x ∈ E := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r c => exact fun v hv => hreal v hv c r
    | add x y hx hy =>
      intro v hv
      rw [← add_assoc]
      exact hy _ (hx v hv)
  simpa only [zero_add] using hall x 0 h0

private theorem map_comp_apply_aux {k : Type u} [CommRing k]
    {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of k))} (p : H₁ ⟶ H₂) (q : H₂ ⟶ H₃)
    (y : rationalPoints H₁) :
    rationalPoints.map (p ≫ q) y = rationalPoints.map q (rationalPoints.map p y) := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    Grp.comp_hom_hom, Category.assoc]

section Units

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

local notation "K" => inertiaFixedField k

/-- If the base change of `iA` factors through the conjugate `h S h⁻¹` of the maximal split
torus of upper building data, then the unramified units of `A` fix the chart `h · A(S)`. -/
theorem isFixedByUnramifiedTorusUnits_translatedApartmentMap
    (C : MaximalUnramified.BuildingData k (baseChanged k K H))
    {A : GroupScheme (Spec (CommRingCat.of k))} (iA : A ⟶ H)
    (e : baseChanged k K A ⟶ C.S.toGrp) (h : rationalPoints (baseChanged k K H))
    (he : (GroupScheme.baseChange (baseMap k K)).map iA =
      e ≫ C.i ≫ ((baseChanged k K H).innerIso h).hom)
    (z : C.Apartment) :
    IsFixedByUnramifiedTorusUnits k iA (C.translatedApartmentMap h z) := by
  intro a ha
  have hfix := torusUnitApartmentFixation K (MaximalUnramified.valuation k)
    (baseChanged k K A) C.S (baseChanged k K H) C.i C.apartment C.centralizer
    C.isOmegaCompatible e a ha z
  rw [map_comp_apply_aux] at hfix
  have hconj : rationalPoints.map ((GroupScheme.baseChange (baseMap k K)).map iA) a =
      h * rationalPoints.map C.i (rationalPoints.map e a) * h⁻¹ := by
    rw [he, map_comp_apply_aux, map_comp_apply_aux, rationalPoints_map_innerIso]
    rfl
  rw [hconj]
  change (h * rationalPoints.map C.i (rationalPoints.map e a) * h⁻¹) • h • C.apartmentMap z =
    h • C.apartmentMap z
  rw [mul_smul, mul_smul, inv_smul_smul]
  exact congrArg (h • ·) hfix

end Units

set_option maxHeartbeats 4000000 in
/-- **Descent of the apartment formula.** The fixed-point map over the local field is affine
on every apartment of `B(G)`, with values in an apartment of `B(H)` whose torus contains the
image of the maximal split torus. -/
theorem fixedPointApartmentDescent : FixedPointApartmentDescentStatement.{u} := by
  intro 𝔅 hValid k _ _ _ _ G H _ _ hG hH φ hMono BG BH ΓG ΓH eG eH heH hEqH hRangeH
    hApartG hApartH EH hModelH embK hEmbK emb hLift hEq
  let K := inertiaFixedField k
  let BGl := 𝔅.buildingData k G hG
  let BHl := 𝔅.buildingData k H hH
  suffices hone : ∃ (h : rationalPoints H) (f : BGl.S ⟶ BHl.S)
      (a : BGl.Apartment →ᵃ[ℝ] BHl.Apartment),
      CommGroupScheme.groupHom f ≫ BHl.i ≫ (H.innerIso h).hom = BGl.i ≫ φ ∧
      (∀ x, emb (BGl.apartmentMap x) = BHl.translatedApartmentMap h (a x)) ∧
      a.linear.comp (rootAnnihilator BGl.i).mkQ =
        (rootAnnihilator BHl.i).mkQ.comp (cocharacterMapReal f) by
    obtain ⟨h, f, a, hf, ha, hlin⟩ := hone
    show ∀ g : rationalPoints G, ∃ (h : rationalPoints H) (f : BGl.S ⟶ BHl.S)
      (a : BGl.Apartment →ᵃ[ℝ] BHl.Apartment),
      CommGroupScheme.groupHom f ≫ BHl.i ≫ (H.innerIso h).hom =
          BGl.i ≫ (G.innerIso g).hom ≫ φ ∧
        (∀ x, emb (BGl.translatedApartmentMap g x) = BHl.translatedApartmentMap h (a x)) ∧
        a.linear.comp (rootAnnihilator BGl.i).mkQ =
          (rootAnnihilator BHl.i).mkQ.comp (cocharacterMapReal f)
    intro g
    refine ⟨rationalPoints.map φ g * h, f, a, ?_, ?_, hlin⟩
    · calc CommGroupScheme.groupHom f ≫ BHl.i ≫ (H.innerIso (rationalPoints.map φ g * h)).hom
          = (CommGroupScheme.groupHom f ≫ BHl.i ≫ (H.innerIso h).hom) ≫
              (H.innerIso (rationalPoints.map φ g)).hom := by
            rw [H.innerIso_mul_hom]
            simp only [Category.assoc]
        _ = BGl.i ≫ φ ≫ (H.innerIso (rationalPoints.map φ g)).hom := by
            rw [hf, Category.assoc]
        _ = BGl.i ≫ (G.innerIso g).hom ≫ φ :=
            congrArg (BGl.i ≫ ·) (comp_innerIso_hom_comp φ g)
    · intro x
      change emb (g • BGl.apartmentMap x) =
        (rationalPoints.map φ g * h) • BHl.apartmentMap (a x)
      rw [hEq, mul_smul]
      exact congrArg (rationalPoints.map φ g • ·) (ha x)
  -- A reference point of the local apartment of `G` and its image.
  obtain ⟨x₀⟩ : Nonempty BGl.Apartment := inferInstance
  -- UR 2 for `G` on its identity chart.
  obtain ⟨⟨T, iT, fT, hT⟩, hURG⟩ := hApartG 1
  obtain ⟨hK, tG, aG, hKcomm, -, haG, -, -, -⟩ := hURG T iT fT hT
  have haG' : ∀ x, eG (BGl.apartmentMap x) = BG.translatedApartmentMap hK (aG x) := by
    intro x
    rw [← haG x]
    change eG (BGl.apartmentMap x) = eG ((1 : rationalPoints G) • BGl.apartmentMap x)
    rw [one_smul]
  -- The upper apartment formula on the corresponding upper chart.
  obtain ⟨hHK, fK, aK, hfK, haK, -⟩ := hEmbK hK
  -- The base change of `S → G → H` factors through the torus of the upper chart.
  have hsrc : (GroupScheme.baseChange (baseMap k K)).map (BGl.i ≫ φ) =
      ((GroupScheme.baseChange (baseMap k K)).map (CommGroupScheme.groupHom fT) ≫
        CommGroupScheme.groupHom tG.inv ≫ CommGroupScheme.groupHom fK) ≫ BH.i ≫
          ((baseChanged k K H).innerIso hHK).hom := by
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
    have hfK' : CommGroupScheme.groupHom fK ≫ BH.i ≫ ((baseChanged k K H).innerIso hHK).hom =
        BG.i ≫ ((baseChanged k K G).innerIso hK).hom ≫
          (GroupScheme.baseChange (baseMap k K)).map φ := hfK
    rw [Functor.map_comp, h1, Functor.map_comp, h2]
    simp only [Category.assoc]
    rw [hfK']
  -- The unramified units of the image of `S` fix the image of the reference point.
  have hfixed : IsFixedByUnramifiedTorusUnits k (BGl.i ≫ φ) (eH (emb (BGl.apartmentMap x₀))) := by
    rw [hLift, haG', haK]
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
    (emb (BGl.apartmentMap x₀)) hfixed
  -- UR 2 for `H` on that chart.
  obtain ⟨⟨TH, iTH, fTH, hTH⟩, hURH⟩ := hApartH h
  obtain ⟨hK', tH, aH, -, -, haH, -, -, -⟩ := hURH TH iTH fTH hTH
  -- The two affine parametrizations by the real cocharacter space of `S`.
  let pA : V BGl.S →ᵃ[ℝ] BGl.Apartment :=
    (AffineEquiv.vaddConst ℝ x₀).toAffineMap.comp (rootAnnihilator BGl.i).mkQ.toAffineMap
  let qA : V BGl.S →ᵃ[ℝ] BHl.Apartment :=
    (AffineEquiv.vaddConst ℝ w₀).toAffineMap.comp
      ((rootAnnihilator BHl.i).mkQ.comp (cocharacterMapReal f)).toAffineMap
  have hpA (v : V BGl.S) :
      pA v = (Submodule.Quotient.mk v : TranslationSpace BGl.i) +ᵥ x₀ := rfl
  let E : Set (V BGl.S) :=
    {v | emb (BGl.apartmentMap (pA v)) = BHl.chartTranslate h f w₀ v}
  have hchart : ValuationBuildingData.IsChartTorusMap BGl BHl φ 1 h f := by
    unfold ValuationBuildingData.IsChartTorusMap
    rw [innerIso_one_hom, Category.id_comp, hf]
  have h0 : (0 : V BGl.S) ∈ E := by
    change emb (BGl.apartmentMap (pA 0)) = BHl.chartTranslate h f w₀ 0
    rw [ValuationBuildingData.chartTranslate_zero, hpA, Submodule.Quotient.mk_zero, zero_vadd]
    exact hw₀.symm
  have hlat : ∀ v ∈ E, ∀ c : cocharacterLattice BGl.S, v + (-1 : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c
    change emb (BGl.apartmentMap (pA v)) = BHl.chartTranslate h f w₀ v at hv
    change emb (BGl.apartmentMap (pA (v + (-1 : ℝ) ⊗ₜ[ℤ] c))) =
      BHl.chartTranslate h f w₀ (v + (-1 : ℝ) ⊗ₜ[ℤ] c)
    rw [← hchart.latticeSection_smul_chartTranslate c w₀ v, ← hv, ← hEq,
      BGl.latticeSection_smul_apartmentMap]
    congr 2
    simp only [hpA, vadd_vadd, Submodule.Quotient.mk_add, add_comm]
  have hE (v : V BGl.S) : v ∈ E ↔
      (hK'⁻¹ * hHK) • BH.apartmentMap (aK (aG (pA v))) = BH.apartmentMap (aH (qA v)) := by
    have hl : eH (emb (BGl.apartmentMap (pA v))) =
        BH.translatedApartmentMap hHK (aK (aG (pA v))) := by
      rw [hLift, haG', haK]
    have hr : eH (BHl.chartTranslate h f w₀ v) = BH.translatedApartmentMap hK' (aH (qA v)) :=
      haH (qA v)
    change emb (BGl.apartmentMap (pA v)) = BHl.chartTranslate h f w₀ v ↔ _
    rw [← heH.eq_iff, hl, hr]
    change hHK • BH.apartmentMap _ = hK' • BH.apartmentMap _ ↔ _
    rw [mul_smul, inv_smul_eq_iff]
  have hconv : ∀ v ∈ E, ∀ w ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → v + t • (w - v) ∈ E := by
    intro v hv w hw t ht0 ht1
    have hl : v + t • (w - v) = AffineMap.lineMap v w t := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    rw [hl, hE]
    rw [hE] at hv hw
    have hα : aK (aG (pA (AffineMap.lineMap v w t))) =
        AffineMap.lineMap (aK (aG (pA v))) (aK (aG (pA w))) t :=
      (aK.comp (aG.comp pA)).apply_lineMap v w t
    have hβ : aH (qA (AffineMap.lineMap v w t)) =
        AffineMap.lineMap (aH (qA v)) (aH (qA w)) t :=
      (aH.comp qA).apply_lineMap v w t
    have key := BH.apartment.smul_apartmentMap_lineMap_of_two_eq BH.isConnectedReductive
      BH.isMaximalSplitTorus _ _ _ _ _ hv hw ht0 ht1
    calc (hK'⁻¹ * hHK) • BH.apartmentMap (aK (aG (pA (AffineMap.lineMap v w t))))
        = (hK'⁻¹ * hHK) • BH.apartmentMap
            (AffineMap.lineMap (aK (aG (pA v))) (aK (aG (pA w))) t) := by rw [hα]
      _ = BH.apartmentMap (AffineMap.lineMap (aH (qA v)) (aH (qA w)) t) := key
      _ = BH.apartmentMap (aH (qA (AffineMap.lineMap v w t))) := by rw [hβ]
  have hall (v : V BGl.S) : emb (BGl.apartmentMap (pA v)) = BHl.chartTranslate h f w₀ v :=
    mem_of_latticeTranslate_of_segment h0 hlat hconv v
  -- The cocharacter map preserves the central directions.
  have hker : rootAnnihilator BGl.i ≤
      (rootAnnihilator BHl.i).comap (cocharacterMapReal f) := by
    intro v hv
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
    have h1 := hall v
    have h2 := hall 0
    have hp : pA v = pA 0 := by
      rw [hpA, hpA, (Submodule.Quotient.mk_eq_zero _).2 hv, Submodule.Quotient.mk_zero]
    rw [hp, h2] at h1
    change h • BHl.apartmentMap
        ((Submodule.Quotient.mk (cocharacterMapReal f 0) : TranslationSpace BHl.i) +ᵥ w₀) =
      h • BHl.apartmentMap
        ((Submodule.Quotient.mk (cocharacterMapReal f v) : TranslationSpace BHl.i) +ᵥ w₀) at h1
    have h3 := BHl.apartment.apartmentMap_injective BHl.isConnectedReductive
      BHl.isMaximalSplitTorus (MulAction.injective h h1)
    have h4 := vadd_right_cancel w₀ h3
    rw [map_zero, Submodule.Quotient.mk_zero] at h4
    exact h4.symm
  let L := (rootAnnihilator BGl.i).mapQ (rootAnnihilator BHl.i) (cocharacterMapReal f) hker
  let a : BGl.Apartment →ᵃ[ℝ] BHl.Apartment :=
    { toFun := fun x => L (x -ᵥ x₀) +ᵥ w₀
      linear := L
      map_vadd' := fun x v => by
        simp only [vadd_vsub_assoc, map_add, vadd_vadd] }
  refine ⟨h, f, a, hf, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ x₀)
    have hx : x = pA v := by rw [hpA, hv, vsub_vadd]
    have hax : a x = (Submodule.Quotient.mk (cocharacterMapReal f v) : TranslationSpace BHl.i) +ᵥ
        w₀ := by
      change L (x -ᵥ x₀) +ᵥ w₀ = _
      rw [← hv]
      rfl
    rw [hax, hx]
    exact hall v
  · refine LinearMap.ext fun v => ?_
    rfl

end Langlands.Geometry.Building
