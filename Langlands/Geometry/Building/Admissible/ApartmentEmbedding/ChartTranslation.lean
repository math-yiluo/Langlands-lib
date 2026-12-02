import Langlands.Geometry.Building.Admissible.ApartmentEmbeddingStatement
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.ConjugacyBaseChange

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The chosen uniformizer has order one. -/
theorem localFieldOrder_uniformizerUnit :
    localFieldOrder F (SplitTorusValuation.uniformizerUnit F) = 1 := by
  simp [localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A homomorphism of tori sends the point `c(ϖ)` to the point `(c ≫ f)(ϖ)`. -/
theorem map_latticeSection [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A T : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T)
    (c : cocharacterLattice A) :
    rationalPoints.map (CommGroupScheme.groupHom f)
        (CocharacterUniformizer.latticeSection F A (Multiplicative.ofAdd c)) =
      CocharacterUniformizer.latticeSection F T (Multiplicative.ofAdd (c ≫ f)) := by
  change rationalPoints.map (CommGroupScheme.groupHom f)
      (rationalPoints.map (CommGroupScheme.groupHom c) _) =
    rationalPoints.map (CommGroupScheme.groupHom (c ≫ f)) _
  rw [← rationalPoints.map_comp_apply]
  rfl

variable {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom]

section Translation

variable (B : ValuationBuildingData M)

/-- The lift `B.translation = −ω_Z` in `V(S)` of KP's translation, evaluated at the point `c(ϖ)`
of the maximal split torus, is `(-1) ⊗ c`. Its class `ν(c(ϖ)) = [(-1) ⊗ c]` in the translation
space `V(S)/V(S)^Φ` of the apartment is KP's translation (Axiom 4.1.4 (A 1)). -/
theorem translation_latticeSection (c : cocharacterLattice B.S) :
    (B.translation (rationalPoints.map B.centralizer.s
        (CocharacterUniformizer.latticeSection F B.S (Multiplicative.ofAdd c)))).toAdd =
      (-1 : ℝ) ⊗ₜ[ℤ] c := by
  have h := (IntegerValuationBuildingData.ofLocal B).translation_cocharacterCentralizerPoint
    c (SplitTorusValuation.uniformizerUnit F)
  rw [IntegerValuationBuildingData.ofLocal_translation, IntegerValuation.order_normalized,
    localFieldOrder_uniformizerUnit] at h
  exact h

/-- The point `c(ϖ)` of the maximal split torus acts on the apartment by the translation by
`(-1) ⊗ c`. -/
theorem latticeSection_smul_apartmentMap (c : cocharacterLattice B.S) (x : B.Apartment) :
    rationalPoints.map B.i
        (CocharacterUniformizer.latticeSection F B.S (Multiplicative.ofAdd c)) •
        B.apartmentMap x =
      B.apartmentMap
        ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] c) : TranslationSpace B.i) +ᵥ x) := by
  rw [← B.translation_latticeSection c, ← B.centralizer_smul_apartmentMap,
    ← rationalPoints.map_comp_apply, B.centralizer.comp_eq]

end Translation

section Chart

variable (B' : ValuationBuildingData M) {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- `h · (φ_*(v + w) + y₀) = h · (φ_* w + (φ_* v + y₀))`. -/
theorem chartTranslate_add (h : rationalPoints M) (φ : T ⟶ B'.S) (y₀ : B'.Apartment)
    (v w : V T) :
    B'.chartTranslate h φ y₀ (v + w) =
      B'.chartTranslate h φ
        ((Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace B'.i) +ᵥ y₀) w := by
  simp only [chartTranslate, map_add, Submodule.Quotient.mk_add, vadd_vadd, add_comm]

/-- The translate by `0` is the base point `h · y₀`. -/
@[simp] theorem chartTranslate_zero (h : rationalPoints M) (φ : T ⟶ B'.S) (y₀ : B'.Apartment) :
    B'.chartTranslate h φ y₀ 0 = B'.translatedApartmentMap h y₀ := by
  simp only [chartTranslate, map_zero, Submodule.Quotient.mk_zero, zero_vadd]

/-- `g · (h · (φ_* v + y₀)) = (g h) · (φ_* v + y₀)`. -/
theorem smul_chartTranslate (g h : rationalPoints M) (φ : T ⟶ B'.S) (y₀ : B'.Apartment)
    (v : V T) :
    g • B'.chartTranslate h φ y₀ v = B'.chartTranslate (g * h) φ y₀ v := by
  simp only [chartTranslate, translatedApartmentMap_mul]

end Chart

section ChartTorusMap

variable {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {h : rationalPoints M} {φ : BG.S ⟶ BM.S}

/-- The defining identity of `IsChartTorusMap` at `g = 1`. -/
theorem IsChartTorusMap.comp_eq (hφ : IsChartTorusMap BG BM eM 1 h φ) :
    BG.i ≫ eM = CommGroupScheme.groupHom φ ≫ BM.i ≫ (M.innerIso h).hom := by
  have := hφ
  rw [IsChartTorusMap, innerIso_one_hom, Category.id_comp] at this
  exact this

/-- Under `IsChartTorusMap`, the image of a point of `S` is the conjugate by `h` of the image of
its image in `S'`. -/
theorem IsChartTorusMap.map_map (hφ : IsChartTorusMap BG BM eM 1 h φ)
    (s : rationalPoints BG.S.toGrp) :
    rationalPoints.map eM (rationalPoints.map BG.i s) =
      h * rationalPoints.map BM.i (rationalPoints.map (CommGroupScheme.groupHom φ) s) * h⁻¹ := by
  have hφ' := hφ.comp_eq
  rw [← rationalPoints.map_comp_apply, hφ', rationalPoints.map_comp_apply,
    rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
  rfl

/-- The point `c(ϖ)` of `S` acts on the chart translates by the translation by `(-1) ⊗ c`. -/
theorem IsChartTorusMap.latticeSection_smul_chartTranslate
    (hφ : IsChartTorusMap BG BM eM 1 h φ) (c : cocharacterLattice BG.S) (y₀ : BM.Apartment)
    (v : V BG.S) :
    rationalPoints.map eM (rationalPoints.map BG.i
        (CocharacterUniformizer.latticeSection F BG.S (Multiplicative.ofAdd c))) •
        BM.chartTranslate h φ y₀ v =
      BM.chartTranslate h φ y₀ (v + (-1 : ℝ) ⊗ₜ[ℤ] c) := by
  rw [hφ.map_map, map_latticeSection]
  simp only [chartTranslate, translatedApartmentMap, mul_smul, inv_smul_smul,
    latticeSection_smul_apartmentMap, vadd_vadd, map_add, cocharacterMapReal_tmul,
    Submodule.Quotient.mk_add, add_comm]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `CommGroupScheme.groupHom` preserves composition. -/
theorem groupHom_comp' {A B C : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B)
    (g : B ⟶ C) :
    CommGroupScheme.groupHom (f ≫ g) =
      CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g :=
  rfl

/-- For `n ∈ N_G(S)(F)`, the apartment `e_M(n) h · A(S')` contains `S` through `σ_n⁻¹ ≫ φ`,
where `σ_n` is the automorphism of `S` induced by `n`. -/
theorem IsChartTorusMap.normalizer (hφ : IsChartTorusMap BG BM eM 1 h φ)
    (n : normalizerPoints BG.i) :
    IsChartTorusMap BG BM eM 1 (rationalPoints.map eM (n : rationalPoints G) * h)
      ((normalizingAut BG.i n).inv ≫ φ) := by
  have hφ' := hφ.comp_eq
  have hn : BG.i ≫ (G.innerIso (n : rationalPoints G)).hom =
      CommGroupScheme.groupHom (normalizingAut BG.i n).hom ≫ BG.i :=
    isNormalizingPoint_normalizingAut BG.i n
  have hc : eM ≫ (M.innerIso (rationalPoints.map eM (n : rationalPoints G))).hom =
      (G.innerIso (n : rationalPoints G)).hom ≫ eM :=
    comp_innerIso_hom_comp eM (n : rationalPoints G)
  have hσ : CommGroupScheme.groupHom (normalizingAut BG.i n).inv ≫
      CommGroupScheme.groupHom (normalizingAut BG.i n).hom = 𝟙 _ := by
    rw [← groupHom_comp', Iso.inv_hom_id]
    rfl
  unfold IsChartTorusMap
  rw [innerIso_one_hom, Category.id_comp, innerIso_mul_hom]
  calc BG.i ≫ eM
      = CommGroupScheme.groupHom (normalizingAut BG.i n).inv ≫
          CommGroupScheme.groupHom (normalizingAut BG.i n).hom ≫ BG.i ≫ eM := by
        rw [← Category.assoc, hσ, Category.id_comp]
    _ = CommGroupScheme.groupHom (normalizingAut BG.i n).inv ≫
          (BG.i ≫ (G.innerIso (n : rationalPoints G)).hom) ≫ eM := by
        rw [hn, Category.assoc]
    _ = CommGroupScheme.groupHom (normalizingAut BG.i n).inv ≫ BG.i ≫ eM ≫
          (M.innerIso (rationalPoints.map eM (n : rationalPoints G))).hom := by
        rw [hc, Category.assoc]
    _ = CommGroupScheme.groupHom (normalizingAut BG.i n).inv ≫
          (CommGroupScheme.groupHom φ ≫ BM.i ≫ (M.innerIso h).hom) ≫
          (M.innerIso (rationalPoints.map eM (n : rationalPoints G))).hom := by
        rw [← Category.assoc BG.i, hφ']
    _ = _ := by
        rw [groupHom_comp']
        simp only [Category.assoc]

end ChartTorusMap

section Normalizer

variable {S T : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [Mono i.hom.hom.left]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] in
/-- The cocharacter map of `σ_n⁻¹ ≫ φ` undoes the action of `n` on `V(S)`. -/
theorem cocharacterMapReal_normalizer_smul (n : normalizerPoints i) (φ : S ⟶ T) (v : V S) :
    cocharacterMapReal ((normalizingAut i n).inv ≫ φ) (n • v) = cocharacterMapReal φ v := by
  induction v using TensorProduct.inductionOn with
  | tmul r c =>
    change cocharacterMapReal _ (RealTorusSpace.normalizerAction i n (r ⊗ₜ c)) = _
    rw [normalizerAction_tmul, cocharacterMapReal_tmul, cocharacterMapReal_tmul,
      Category.assoc, Iso.hom_inv_id_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]

variable {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {h : rationalPoints M} {φ : BG.S ⟶ BM.S}

/-- `e_M(n) · (h · (φ_* v + y₀)) = (e_M(n) h) · ((σ_n⁻¹ ≫ φ)_* (n · v) + y₀)`. -/
theorem normalizer_smul_chartTranslate (n : normalizerPoints BG.i) (y₀ : BM.Apartment)
    (v : V BG.S) :
    rationalPoints.map eM (n : rationalPoints G) • BM.chartTranslate h φ y₀ v =
      BM.chartTranslate (rationalPoints.map eM (n : rationalPoints G) * h)
        ((normalizingAut BG.i n).inv ≫ φ) y₀ (n • v) := by
  rw [smul_chartTranslate]
  simp only [chartTranslate, cocharacterMapReal_normalizer_smul]

end Normalizer

end Langlands.Geometry.Building.ValuationBuildingData
