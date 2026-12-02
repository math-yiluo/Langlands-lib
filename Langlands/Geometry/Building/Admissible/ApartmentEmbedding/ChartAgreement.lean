import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartMetric
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ApartmentEmbedding

open ValuationBuildingData

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]

section Distance

variable {B : ValuationBuildingData M} {m : MetricSpace B.ReducedBuilding}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- For a chart metric, the distance between the translates by `a` and `b` in one chart is
`‖[φ_* (a - b)]‖`, the norm in `V(S')/V(S')^Φ` of the class of `φ_* (a - b)`. As a function of
`a - b` this is only a seminorm. -/
theorem IsChartMetric.dist_chartTranslate (hm : IsChartMetric B m) (h : rationalPoints M)
    (φ : T ⟶ B.S) (y : B.Apartment) (a b : V T) :
    @dist _ m.toDist (B.chartTranslate h φ y a) (B.chartTranslate h φ y b) =
      ‖(Submodule.Quotient.mk (cocharacterMapReal φ (a - b)) : TranslationSpace B.i)‖ := by
  simp only [chartTranslate, translatedApartmentMap]
  rw [hm.smul_apartmentMap, dist_vadd_cancel_right, dist_eq_norm, map_sub,
    Submodule.Quotient.mk_sub]

/-- `‖[φ_* (r • x)]‖ = |r| ‖[φ_* x]‖` in `V(S')/V(S')^Φ`. -/
theorem norm_mk_cocharacterMapReal_smul (φ : T ⟶ B.S) (r : ℝ) (x : V T) :
    ‖(Submodule.Quotient.mk (cocharacterMapReal φ (r • x)) : TranslationSpace B.i)‖ =
      |r| * ‖(Submodule.Quotient.mk (cocharacterMapReal φ x) : TranslationSpace B.i)‖ := by
  rw [map_smul, Submodule.Quotient.mk_smul, norm_smul, Real.norm_eq_abs]

end Distance

section Agreement

variable {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {m : MetricSpace BM.ReducedBuilding}

/-- Two charts of `B(M)` through which the maximal split torus `S` of `G` acts, and which agree
at the translation `0`, agree at every translation. -/
theorem IsChartMetric.chartTranslate_eq (hm : IsChartMetric BM m)
    {h₁ h₂ : rationalPoints M} {φ₁ φ₂ : BG.S ⟶ BM.S} {y₁ y₂ : BM.Apartment}
    (hφ₁ : IsChartTorusMap BG BM eM 1 h₁ φ₁) (hφ₂ : IsChartTorusMap BG BM eM 1 h₂ φ₂)
    (h0 : BM.chartTranslate h₁ φ₁ y₁ 0 = BM.chartTranslate h₂ φ₂ y₂ 0) :
    BM.chartTranslate h₁ φ₁ y₁ = BM.chartTranslate h₂ φ₂ y₂ := by
  let _ : MetricSpace BM.ReducedBuilding := m
  let E : Set (V BG.S) :=
    {v | BM.chartTranslate h₁ φ₁ y₁ v = BM.chartTranslate h₂ φ₂ y₂ v}
  -- the agreement set is stable under the lattice translations
  have hlat : ∀ v ∈ E, ∀ c : cocharacterLattice BG.S, v + (1 : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c
    have e₁ := hφ₁.latticeSection_smul_chartTranslate (-c) y₁ v
    have e₂ := hφ₂.latticeSection_smul_chartTranslate (-c) y₂ v
    have hc : (-1 : ℝ) ⊗ₜ[ℤ] (-c) = (1 : ℝ) ⊗ₜ[ℤ] c := by
      rw [tmul_neg, neg_tmul, neg_neg]
    rw [hc] at e₁ e₂
    change BM.chartTranslate h₁ φ₁ y₁ _ = BM.chartTranslate h₂ φ₂ y₂ _
    rw [← e₁, ← e₂]
    exact congrArg _ hv
  have hint : ∀ v ∈ E, ∀ (c : cocharacterLattice BG.S) (k : ℤ), v + (k : ℝ) ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c k
    have hk : (k : ℝ) ⊗ₜ[ℤ] c = (1 : ℝ) ⊗ₜ[ℤ] (k • c) := by
      rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    rw [hk]
    exact hlat v hv _
  -- the agreement set is convex, by uniqueness of geodesics
  have hconv : ∀ v ∈ E, ∀ w ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → v + t • (w - v) ∈ E := by
    intro v hv w hw t ht0 ht1
    change BM.chartTranslate h₁ φ₁ y₁ v = BM.chartTranslate h₂ φ₂ y₂ v at hv
    change BM.chartTranslate h₁ φ₁ y₁ w = BM.chartTranslate h₂ φ₂ y₂ w at hw
    have hX := hm.nonpositivelyCurved
    have d₁ := hm.dist_chartTranslate h₁ φ₁ y₁
    have d₂ := hm.dist_chartTranslate h₂ φ₂ y₂
    set x := w - v with hx
    have hN : ‖(Submodule.Quotient.mk (cocharacterMapReal φ₁ x) : TranslationSpace BM.i)‖ =
        ‖(Submodule.Quotient.mk (cocharacterMapReal φ₂ x) : TranslationSpace BM.i)‖ := by
      have a₁ := d₁ w v
      have a₂ := d₂ w v
      rw [hw, hv, a₂] at a₁
      exact a₁.symm
    have hs₁ : v - (v + t • x) = (-t) • x := by rw [sub_add_cancel_left, neg_smul]
    have hs₂ : v + t • x - w = (t - 1) • x := by
      rw [hx, sub_smul, one_smul, smul_sub]; abel
    have hs₃ : v - w = (-1 : ℝ) • x := by rw [hx, neg_one_smul, neg_sub]
    apply Metric.KP.eq_of_dist_eq_of_dist_add_eq hX (x := BM.chartTranslate h₁ φ₁ y₁ v)
      (y := BM.chartTranslate h₁ φ₁ y₁ w)
    · rw [d₁, congrArg (fun z => dist z (BM.chartTranslate h₂ φ₂ y₂ (v + t • x))) hv, d₂, hs₁,
        norm_mk_cocharacterMapReal_smul, norm_mk_cocharacterMapReal_smul, hN]
    · rw [d₁, hw, d₂, hs₂, norm_mk_cocharacterMapReal_smul, norm_mk_cocharacterMapReal_smul, hN]
    · rw [d₁, d₁, d₁, hs₁, hs₂, hs₃, norm_mk_cocharacterMapReal_smul,
        norm_mk_cocharacterMapReal_smul, norm_mk_cocharacterMapReal_smul, abs_neg, abs_neg,
        abs_one, abs_of_nonneg ht0, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
      ring
  -- real multiples of lattice vectors
  have hreal : ∀ v ∈ E, ∀ (c : cocharacterLattice BG.S) (r : ℝ), v + r ⊗ₜ[ℤ] c ∈ E := by
    intro v hv c r
    have h0' := hint v hv c ⌊r⌋
    have h1' := hint v hv c (⌊r⌋ + 1)
    have hc := hconv _ h0' _ h1' (r - ⌊r⌋) (sub_nonneg.2 (Int.floor_le r))
      (by linarith [Int.lt_floor_add_one r])
    convert hc using 1
    rw [add_sub_add_left_eq_sub, ← sub_tmul, Int.cast_add, Int.cast_one, add_sub_cancel_left,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, add_assoc, ← add_tmul, add_sub_cancel]
  have hall : ∀ x : V BG.S, ∀ v ∈ E, v + x ∈ E := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r c => exact fun v hv => hreal v hv c r
    | add x y hx hy =>
      intro v hv
      rw [← add_assoc]
      exact hy _ (hx v hv)
  funext v
  have := hall v 0 h0
  rwa [zero_add] at this

end Agreement

section Normalizer

variable {BG : ValuationBuildingData G} {BM : ValuationBuildingData M} {eM : G ⟶ M}
  {m : MetricSpace BM.ReducedBuilding} {h : rationalPoints M} {φ : BG.S ⟶ BM.S}

/-- If `e_M(n)` moves `h · y₀` to its translate by `u`, then `e_M(n)` acts on the whole chart
by `v ↦ u + n · v`. -/
theorem IsChartMetric.normalizer_smul_chartTranslate_eq (hm : IsChartMetric BM m)
    (hφ : IsChartTorusMap BG BM eM 1 h φ) (n : normalizerPoints BG.i) (y₀ : BM.Apartment)
    (u : V BG.S)
    (hu : rationalPoints.map eM (n : rationalPoints G) • BM.translatedApartmentMap h y₀ =
      BM.chartTranslate h φ y₀ u) (v : V BG.S) :
    rationalPoints.map eM (n : rationalPoints G) • BM.chartTranslate h φ y₀ v =
      BM.chartTranslate h φ y₀ (u + n • v) := by
  have heq := hm.chartTranslate_eq (hφ.normalizer n) hφ
    (y₁ := y₀) (y₂ := (Submodule.Quotient.mk (cocharacterMapReal φ u) : TranslationSpace BM.i)
      +ᵥ y₀) (by
      have h00 := normalizer_smul_chartTranslate (eM := eM) (h := h) (φ := φ) n y₀ 0
      rw [smul_zero] at h00
      rw [← h00, chartTranslate_zero, hu, ← chartTranslate_add, add_zero])
  rw [normalizer_smul_chartTranslate, heq, chartTranslate_add]

end Normalizer

end Langlands.Geometry.Building.ApartmentEmbedding
