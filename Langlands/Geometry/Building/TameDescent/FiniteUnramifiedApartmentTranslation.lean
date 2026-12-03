import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.Geometry.Building.DescendedApartmentLinearPart
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation

/-! # Affine descent from cocharacter translations -/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

section Affine

variable {A V₁ V₂ X Y Z : Type u} [AddCommGroup A]
  [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ X]
  [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ Y]

private theorem lineMap_smul_vadd (x : X) (v : V₁) (a b t : ℝ) :
    AffineMap.lineMap (a • v +ᵥ x) (b • v +ᵥ x) t =
      AffineMap.lineMap a b t • v +ᵥ x := by
  simpa only [AffineMap.lineMap_vadd_apply] using
    ((AffineMap.lineMap x (v +ᵥ x)).apply_lineMap a b t).symm

variable (β : X → Z) (chart : Y → Z)

private theorem transport_cocharacterTranslations
    (p : ℝ ⊗[ℤ] A →ₗ[ℝ] V₁) (q : ℝ ⊗[ℤ] A →ₗ[ℝ] V₂)
    (hseg : ∀ {x₀ x₁ : X} {y₀ y₁ : Y}, β x₀ = chart y₀ → β x₁ = chart y₁ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        β (AffineMap.lineMap x₀ x₁ t) = chart (AffineMap.lineMap y₀ y₁ t))
    (hgen : ∀ (c : A) {x : X} {y : Y}, β x = chart y →
      β (p ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ x) = chart (q ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ y))
    (v : ℝ ⊗[ℤ] A) {x : X} {y : Y} (hxy : β x = chart y) :
    β (p v +ᵥ x) = chart (q v +ᵥ y) := by
  induction v using TensorProduct.inductionOn generalizing x y with
  | tmul r c =>
    have hZ (m : ℤ) := hgen (m • c) hxy
    simp only [TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul] at hZ
    let n : ℤ := ⌊-r⌋
    let t : ℝ := -r - (n : ℝ)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      exact ⟨sub_nonneg.mpr (Int.floor_le (-r)), by
        dsimp only [t, n]
        linarith [Int.lt_floor_add_one (-r)]⟩
    have hparam : AffineMap.lineMap (n : ℝ) ((n + 1 : ℤ) : ℝ) t = -r := by
      rw [AffineMap.lineMap_apply_ring', Int.cast_add, Int.cast_one]
      dsimp only [t]
      ring
    have h := hseg (hZ n) (hZ (n + 1)) t ht
    rw [lineMap_smul_vadd, lineMap_smul_vadd, hparam] at h
    have hr : r ⊗ₜ[ℤ] c = (-r) • ((-1 : ℝ) ⊗ₜ[ℤ] c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, neg_mul_neg, mul_one]
    rwa [hr, map_smul, map_smul]
  | add v w hv hw =>
    rw [map_add, map_add, ← vadd_vadd, ← vadd_vadd]
    exact hv (hw hxy)

/-- Agreement at a point, on cocharacter translations and on segments gives
an affine chart factorization with the prescribed linear part. -/
theorem exists_affine_of_apartmentTranslations
    (P : Submodule ℝ (ℝ ⊗[ℤ] A)) (q : ℝ ⊗[ℤ] A →ₗ[ℝ] V₂)
    (β : X → Z) (chart : Y → Z) [AddTorsor (ℝ ⊗[ℤ] A ⧸ P) X]
    (hchart : Function.Injective chart) (x : X) (y : Y) (hxy : β x = chart y)
    (hseg : ∀ {x₀ x₁ : X} {y₀ y₁ : Y}, β x₀ = chart y₀ → β x₁ = chart y₁ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        β (AffineMap.lineMap x₀ x₁ t) = chart (AffineMap.lineMap y₀ y₁ t))
    (hgen : ∀ (c : A) {x : X} {y : Y}, β x = chart y →
      β (P.mkQ ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ x) = chart (q ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ y)) :
    ∃ a : X →ᵃ[ℝ] Y, (∀ z, β z = chart (a z)) ∧ a.linear.comp P.mkQ = q := by
  have htrans (v : ℝ ⊗[ℤ] A) :=
    transport_cocharacterTranslations β chart P.mkQ q hseg hgen v hxy
  have hker : P ≤ LinearMap.ker q := by
    intro v hv
    have hv0 : P.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hv
    have h := htrans v
    rw [hv0, zero_vadd, hxy] at h
    rw [LinearMap.mem_ker]
    exact vadd_right_cancel y ((hchart h).symm.trans (zero_vadd _ _).symm)
  let a : X →ᵃ[ℝ] Y :=
    ⟨fun z => P.liftQ q hker (z -ᵥ x) +ᵥ y, P.liftQ q hker, by
      intro z v
      rw [vadd_vsub_assoc, map_add, vadd_vadd]⟩
  refine ⟨a, ?_, P.liftQ_mkQ q hker⟩
  intro z
  obtain ⟨v, hv⟩ := P.mkQ_surjective (z -ᵥ x)
  have hz : P.mkQ v +ᵥ x = z := by rw [hv, vsub_vadd]
  have h := htrans v
  rw [hz] at h
  change β z = chart (P.liftQ q hker (z -ᵥ x) +ᵥ y)
  rw [← hv]
  exact h

end Affine

namespace ValuationBuildingData

section Translation

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (B : ValuationBuildingData G) (C : ValuationBuildingData (baseChanged F l G))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem cocharacterPoint_smul_apartmentMap (c : cocharacterLattice C.S)
    (t : lˣ) (y : C.Apartment) :
    rationalPoints.map C.i (CocharacterUniformizer.cocharacterPoints l C.S c t) •
        C.apartmentMap y =
      C.apartmentMap
        ((Submodule.Quotient.mk ((-localFieldOrder l t) ⊗ₜ[ℤ] c) :
          TranslationSpace C.i) +ᵥ y) := by
  have h := (IntegerValuationBuildingData.ofLocal C).translation_cocharacterCentralizerPoint c t
  rw [IntegerValuationBuildingData.ofLocal_translation, IntegerValuation.order_normalized] at h
  change (C.translation (rationalPoints.map C.centralizer.s
    (CocharacterUniformizer.cocharacterPoints l C.S c t))).toAdd = _ at h
  rw [← h, ← C.centralizer_smul_apartmentMap, ← rationalPoints.map_comp_apply,
    C.centralizer.comp_eq]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Equivariance identifies the translations by a cocharacter at a base
uniformizer in two charts related by a split-torus factorization. -/
theorem finiteUnramified_cocharacterTranslation
    (b : B.ReducedBuilding → C.ReducedBuilding)
    (heq : ∀ (g : rationalPoints G) x, b (g • x) = rationalExtend F l G g • b x)
    (hval : IsRamificationIndex F l 1)
    (h : rationalPoints (baseChanged F l G))
    (f : (CommGroupScheme.baseChange (baseMap F l)).obj B.S ⟶ C.S)
    (hf : CommGroupScheme.groupHom f ≫ C.i ≫ ((baseChanged F l G).innerIso h).hom =
      (GroupScheme.baseChange (baseMap F l)).map B.i)
    (c : cocharacterLattice B.S) {x : B.Apartment} {y : C.Apartment}
    (hxy : b (B.apartmentMap x) = C.translatedApartmentMap h y) :
    let q := (rootAnnihilator C.i).mkQ.comp ((cocharacterMapReal f).comp
      (splitCocharacterBaseChange (K := l) B.S B.isMaximalSplitTorus.1.1).toLinearMap)
    b (B.apartmentMap ((rootAnnihilator B.i).mkQ ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ x)) =
      C.translatedApartmentMap h (q ((-1 : ℝ) ⊗ₜ[ℤ] c) +ᵥ y) := by
  let t := SplitTorusValuation.uniformizerUnit F
  let t' := Units.map (algebraMap F l).toMonoidHom t
  let c' := cocharacterLattice.baseChange (baseMap F l) B.S c ≫ f
  have ht : localFieldOrder l t' = 1 := by
    simpa only [t, t', Nat.cast_one, one_mul, localFieldOrder_uniformizerUnit] using hval t
  have hp :
      rationalExtend F l G
          (rationalPoints.map B.i (CocharacterUniformizer.cocharacterPoints F B.S c t)) =
        h * rationalPoints.map C.i (CocharacterUniformizer.cocharacterPoints l C.S c' t') *
          h⁻¹ := by
    rw [rationalExtend_map, rationalExtend_cocharacterPoints, ← hf,
      rationalPoints.map_comp_apply, rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    rfl
  change b (B.apartmentMap ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] c) :
      TranslationSpace B.i) +ᵥ x)) =
    h • C.apartmentMap ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] c') :
      TranslationSpace C.i) +ᵥ y)
  rw [← B.latticeSection_smul_apartmentMap c x, heq, hxy]
  change _ • (h • C.apartmentMap y) = _
  change rationalExtend F l G
      (rationalPoints.map B.i (CocharacterUniformizer.cocharacterPoints F B.S c t)) •
        (h • C.apartmentMap y) = _
  rw [hp, mul_smul, inv_smul_smul, mul_smul, cocharacterPoint_smul_apartmentMap, ht]

end Translation

end ValuationBuildingData
end Langlands.Geometry.Building
