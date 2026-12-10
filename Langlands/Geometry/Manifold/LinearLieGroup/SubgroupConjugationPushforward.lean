import Langlands.Geometry.Manifold.LinearLieGroup.SubgroupConjugationQuotient

/-! # Local measure on the conjugation quotient -/

noncomputable section

open Set Filter NormedSpace MeasureTheory Topology
open scoped Topology ENNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup

namespace ConjugationQuotient

variable {G B : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G)
  [MeasurableSpace B] [MeasurableSpace H]

/-- The quotient measure obtained from representatives whose first coordinate
comes from a Haar factorization. -/
def factorizationMeasure (μH : Measure H) (τ : Measure B) (β : B → G) :
    Measure (ConjugationQuotient H) :=
  Measure.map (fun z : B × H => mk H (β z.1) z.2) (τ.prod μH)

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [BorelSpace H]

theorem measurable_mk_factorization (β : B → G) (hβ : Measurable β) :
    Measurable (fun z : B × H => mk H (β z.1) z.2) := by
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact (isOpenQuotientMap_mk H).continuous.measurable.comp
    ((hβ.comp measurable_fst).prodMk measurable_snd)

theorem lintegral_factorizationMeasure (μH : Measure H) [SFinite μH]
    (τ : Measure B) (β : B → G) (hβ : Measurable β)
    {F : ConjugationQuotient H → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂factorizationMeasure H μH τ β =
      ∫⁻ t, ∫⁻ u, F (mk H (β t) u) ∂μH ∂τ := by
  have hm := measurable_mk_factorization H β hβ
  rw [factorizationMeasure, lintegral_map hF hm]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

end ConjugationQuotient

namespace IsExpLieAlgebra

open ConjugationQuotient hiding mk

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {d : ℕ}
  (h : IsExpLieAlgebra G 𝔤) (b : Module.Basis (Fin d) ℝ 𝔤) {p : 𝔤 →ₗ[ℝ] 𝔤}
  {H : Subgroup G} {W : Submodule ℝ 𝔤} (hpW : ∀ z, p z ∈ W) (hH : IsExpLieSubgroup H W)

section Slice

variable [MeasurableSpace H] [MeasurableMul H] (μH : Measure H)
  [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]

omit [FiniteDimensional ℝ 𝔸] in
/-- Integrating along the subgroup coordinate of a quotient chart is equivalent
to integrating along the left coset in the translation chart. -/
theorem lintegral_subgroupOrbitSlice (hp : ∀ z, p (p z) = p z) {r r₀ : ℝ} (hr : 0 < r)
    (hr₀ : 0 < r₀) (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀))
    (g₀ : G) (u₀ : H) {F : ConjugationQuotient H → ℝ≥0∞}
    (hF : ∀ q ∉ h.subgroupOrbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀, F q = 0)
    {f₀ : G → ℝ≥0∞}
    (hf₀ : ∀ v ∈ sliceBox b p r r₀,
      f₀ (h.translationChart b p v) = F (h.subgroupOrbitChart b hpW hH g₀ u₀ v))
    (hf₀' : ∀ g ∉ h.translationChart b p '' sliceBox b p r r₀, f₀ g = 0) (x : G) :
    ∫⁻ u, F (ConjugationQuotient.mk H x u) ∂μH = ∫⁻ a : H, f₀ ((a : G) * x * g₀⁻¹) ∂μH := by
  let V := sliceBox b p r r₀
  let Θ := h.translationChart b p
  let C := h.subgroupOrbitChart b hpW hH g₀ u₀
  let E := h.subgroupSliceExp b hpW hH
  let T : (Fin d → ℝ) → G := fun v => h.expG (-sliceX b p v)
  let vX := fun v => b.equivFun (sliceX b p v + sliceY b p 0)
  have h0 : (0 : Fin d → ℝ) ∈ V := by simp [V, sliceBox, hr, hr₀]
  have hvX : ∀ v ∈ V, vX v ∈ V :=
    fun _ hv => equivFun_add_mem_sliceBox b hp hv.1 h0.2
  have hΘX : ∀ v, Θ (vX v) = T v := by
    intro v
    change h.translationChart b p (vX v) = T v
    dsimp only [vX]
    rw [h.translationChart_equivFun_add b hp, map_zero, h.expG_zero, one_mul]
  have hUnique {w v : Fin d → ℝ} (hw : w ∈ V) (hv : v ∈ V) {a : H}
      (ha : T w = (a : G) * T v) : T w = T v ∧ a = 1 := by
    have key := hUD (vX w) (hvX w hw) v hv a a.2 ((hΘX w).trans ha)
    change sliceX b p (vX w) = sliceX b p v ∧ (a : G) = h.expG (sliceY b p (vX w)) at key
    dsimp only [vX] at key
    rw [sliceX_equivFun_add b (proj_sliceX b hp w) (proj_sliceY b hp 0),
      sliceY_equivFun_add b (proj_sliceX b hp w) (proj_sliceY b hp 0),
      map_zero, h.expG_zero] at key
    exact ⟨congrArg (fun X => h.expG (-X)) key.1, Subtype.ext key.2⟩
  by_cases hx : ∃ v ∈ V, ∃ c : H, x = (c : G) * (T v * g₀)
  · obtain ⟨v, hv, c, rfl⟩ := hx
    let L : H → ℝ≥0∞ := fun u => F (ConjugationQuotient.mk H ((c : G) * (T v * g₀)) u)
    have hL : ∫⁻ u, L u ∂μH = ∫⁻ a : H, F (ConjugationQuotient.mk H (T v * g₀) (u₀ * a)) ∂μH := by
      calc
        _ = ∫⁻ u, L (u * c⁻¹) ∂μH := (lintegral_mul_right_eq_self L c⁻¹).symm
        _ = ∫⁻ u, L (c * u * c⁻¹) ∂μH :=
          (lintegral_mul_left_eq_self (fun u => L (u * c⁻¹)) c).symm
        _ = ∫⁻ u, F (ConjugationQuotient.mk H (T v * g₀) u) ∂μH := by simp only [L, mk_translate]
        _ = _ := (lintegral_mul_left_eq_self (fun u => F (ConjugationQuotient.mk H (T v * g₀) u)) u₀).symm
    have hR : ∫⁻ a : H, f₀ ((a : G) * ((c : G) * (T v * g₀)) * g₀⁻¹) ∂μH =
        ∫⁻ a : H, f₀ ((a : G) * T v) ∂μH := by
      calc
        _ = ∫⁻ a : H, f₀ (((a * c : H) : G) * T v) ∂μH := by
          apply lintegral_congr
          intro a
          simp [mul_assoc]
        _ = _ := lintegral_mul_right_eq_self (fun a : H => f₀ ((a : G) * T v)) c
    change ∫⁻ u, L u ∂μH = _
    rw [hL, hR]
    apply lintegral_congr
    intro a
    by_cases ha : (a : G) * T v ∈ Θ '' V
    · obtain ⟨w, hw, hwa⟩ := ha
      obtain ⟨hX, haE⟩ := hUD w hw v hv a a.2 hwa
      have hTw : T w = T v := congrArg (fun X => h.expG (-X)) hX
      have hEw : E w = a := Subtype.ext haE.symm
      have hc : C w = ConjugationQuotient.mk H (T v * g₀) (u₀ * a) := by
        change ConjugationQuotient.mk H (T w * g₀) (u₀ * E w) = _
        rw [hTw, hEw]
      rw [← hwa]
      exact (hf₀ w hw).trans (congrArg F hc) |>.symm
    · rw [hf₀' _ ha]
      apply hF
      rintro ⟨w, hw, hc⟩
      change ConjugationQuotient.mk H (T w * g₀) (u₀ * E w) = ConjugationQuotient.mk H (T v * g₀) (u₀ * a) at hc
      obtain ⟨δ, hδ, hδu⟩ := (mk_eq_mk_iff H).1 hc
      rw [← mul_assoc] at hδ
      obtain ⟨hTv, hδ1⟩ := hUnique hv hw (mul_right_cancel hδ).symm
      have hEa : E w = a := by simpa [hδ1] using hδu
      exact ha ⟨w, hw, show (E w : G) * T w = (a : G) * T v by rw [hEa, hTv]⟩
  · have hL : ∀ u, F (ConjugationQuotient.mk H x u) = 0 := by
      intro u
      apply hF
      rintro ⟨v, hv, he⟩
      obtain ⟨c, hc, -⟩ := (mk_eq_mk_iff H).1 he
      exact hx ⟨v, hv, c, hc.symm⟩
    have hR : ∀ a : H, f₀ ((a : G) * x * g₀⁻¹) = 0 := by
      intro a
      apply hf₀'
      rintro ⟨v, hv, he⟩
      have hΘ : (E v : G) * T v = (a : G) * x * g₀⁻¹ := he
      refine hx ⟨v, hv, a⁻¹ * E v, ?_⟩
      calc
        x = (a : G)⁻¹ * ((a : G) * x * g₀⁻¹) * g₀ := by group
        _ = _ := by rw [← hΘ]; simp [mul_assoc]
    simp only [hL, hR, lintegral_zero]

end Slice

section Factorization

variable {B : Type*} [MeasurableSpace B] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace H] [BorelSpace H]
  (μG : Measure G) [μG.IsMulRightInvariant]
  (μH : Measure H) [SFinite μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
  (τ : Measure B) [SFinite τ] (β : B → G) (hβ : Measurable β)
  (hμG : μG = Measure.map (fun z : H × B => (z.1 : G) * β z.2) (μH.prod τ))

omit [FiniteDimensional ℝ 𝔸] in
include hβ hμG in
/-- Under a Haar factorization, the integral of a chart supported function on the
quotient is its Haar integral in the translation chart. -/
theorem lintegral_factorizationMeasure_subgroupOrbitChart (hp : ∀ z, p (p z) = p z)
    {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀)) (g₀ : G) (u₀ : H)
    {F : ConjugationQuotient H → ℝ≥0∞} (hFm : Measurable F)
    (hF : ∀ q ∉ h.subgroupOrbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀, F q = 0)
    {f₀ : G → ℝ≥0∞} (hf₀m : Measurable f₀)
    (hf₀ : ∀ v ∈ sliceBox b p r r₀,
      f₀ (h.translationChart b p v) = F (h.subgroupOrbitChart b hpW hH g₀ u₀ v))
    (hf₀' : ∀ g ∉ h.translationChart b p '' sliceBox b p r r₀, f₀ g = 0) :
    ∫⁻ q, F q ∂factorizationMeasure H μH τ β = ∫⁻ g, f₀ g ∂μG := by
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  let f : G → ℝ≥0∞ := fun g => f₀ (g * g₀⁻¹)
  have hm : Measurable (fun z : H × B => (z.1 : G) * β z.2) :=
    ((continuous_subtype_val.measurable.comp measurable_fst).mul (hβ.comp measurable_snd))
  have hfm : Measurable f := hf₀m.comp (measurable_mul_const _)
  calc
    _ = ∫⁻ t, ∫⁻ u, F (ConjugationQuotient.mk H (β t) u) ∂μH ∂τ :=
      lintegral_factorizationMeasure H μH τ β hβ hFm
    _ = ∫⁻ t, ∫⁻ a : H, f ((a : G) * β t) ∂μH ∂τ := by
      apply lintegral_congr
      intro t
      exact h.lintegral_subgroupOrbitSlice b hpW hH μH hp hr hr₀ hUD g₀ u₀ hF hf₀ hf₀' (β t)
    _ = ∫⁻ g, f g ∂μG := by
      rw [hμG, lintegral_map hfm hm]
      exact (lintegral_prod_symm' _ (hfm.comp hm)).symm
    _ = _ := lintegral_mul_right_eq_self f₀ g₀⁻¹

end Factorization

section Denominator

include hH in
/-- The transverse denominator is continuous on the exponential Lie subgroup. -/
theorem continuous_weylDenominator_of_isExpLieSubgroup :
    Continuous fun u : H => h.weylDenominator W (u : G) := by
  classical
  let bq := Module.finBasis ℝ (𝔤 ⧸ W)
  let s : Fin (Module.finrank ℝ (𝔤 ⧸ W)) → 𝔤 := fun j => (W.mkQ_surjective (bq j)).choose
  have hs : ∀ j, W.mkQ (s j) = bq j := fun j => (W.mkQ_surjective (bq j)).choose_spec
  have he : (fun u : H => h.weylDenominator W (u : G)) = fun u : H =>
      Matrix.det (Matrix.of fun i j =>
        (bq.coord i ∘ₗ W.mkQ) (s j - h.adjoint (u : G)⁻¹ (s j))) := by
    funext u
    rw [h.weylDenominator_eq_mapQ_of_isExpLieSubgroup hH u, ← LinearMap.det_toMatrix bq]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, ← hs j, Matrix.of_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rfl
  rw [he]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  change Continuous fun u : H => (bq.coord i ∘ₗ W.mkQ) (s j - h.adjoint (u : G)⁻¹ (s j))
  refine (LinearMap.continuous_of_finiteDimensional (bq.coord i ∘ₗ W.mkQ)).comp
    (f := fun u : H => s j - h.adjoint (u : G)⁻¹ (s j)) (continuous_const.sub ?_)
  refine continuous_induced_rng.2 ?_
  have hu : Continuous fun u : H => (((u : G)⁻¹ : G) : 𝔸ˣ) :=
    continuous_subtype_val.comp (continuous_subtype_val.inv)
  change Continuous fun u : H => ((((u : G)⁻¹ : G) : 𝔸ˣ) : 𝔸) * ((s j : 𝔤) : 𝔸) *
    (((((u : G)⁻¹ : G) : 𝔸ˣ)⁻¹ : 𝔸ˣ) : 𝔸)
  exact ((Units.continuous_val.comp hu).mul continuous_const).mul
    (Units.continuous_coe_inv.comp hu)

include hH in
/-- Conjugation by the subgroup preserves the transverse denominator. -/
theorem weylDenominator_subgroup_conj (a u : H) :
    h.weylDenominator W ((a * u * a⁻¹ : H) : G) = h.weylDenominator W (u : G) := by
  let A (g : H) : Module.End ℝ (𝔤 ⧸ W) :=
    W.mapQ W (h.adjoint (g : G)).toLinearMap
      (fun X hX => h.adjoint_mem_of_isExpLieSubgroup hH g.2 hX)
  have hAd (g k : G) (X : 𝔤) : h.adjoint (g * k) X = h.adjoint g (h.adjoint k X) := by
    apply Subtype.ext
    simp only [adjoint_val, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, mul_assoc]
  have hA (g k : H) : A (g * k) = A g ∘ₗ A k := by
    ext X
    simp only [A, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Subgroup.coe_mul, hAd]
  have hA₁ : A 1 = LinearMap.id := by
    have hAd₁ (X : 𝔤) : h.adjoint 1 X = X := by
      apply Subtype.ext
      simp
    ext X
    simp [A, hAd₁]
  have hD (g : H) : h.weylDenominator W (g : G) = LinearMap.det (LinearMap.id - A g⁻¹) := by
    rw [h.weylDenominator_eq_mapQ_of_isExpLieSubgroup hH]
    congr 1
    ext X
    simp [A, LinearMap.sub_apply]
  have ha : A a ∘ₗ A a⁻¹ = LinearMap.id := by
    rw [← hA, mul_inv_cancel, hA₁]
  have hconj : LinearMap.id - A (a * u * a⁻¹)⁻¹ =
      A a ∘ₗ (LinearMap.id - A u⁻¹) ∘ₗ A a⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, hA, hA, LinearMap.sub_comp, LinearMap.comp_sub,
      LinearMap.id_comp, ha]
  have hdet : LinearMap.det (A a) * LinearMap.det (A a⁻¹) = 1 := by
    rw [← LinearMap.det_comp, ha, LinearMap.det_id]
  rw [hD, hD, hconj, LinearMap.det_comp, LinearMap.det_comp]
  rw [← mul_assoc, mul_right_comm, hdet, one_mul]

/-- The signed transverse denominator descends to the conjugation quotient. -/
def subgroupOrbitDenominator : ConjugationQuotient H → ℝ :=
  lift H (fun _ u => h.weylDenominator W (u : G))
    (fun a _ u => h.weylDenominator_subgroup_conj hH a u)

@[simp] theorem subgroupOrbitDenominator_mk (x : G) (u : H) :
    h.subgroupOrbitDenominator hH (ConjugationQuotient.mk H x u) = h.weylDenominator W (u : G) :=
  rfl

theorem continuous_subgroupOrbitDenominator :
    Continuous (h.subgroupOrbitDenominator hH) :=
  continuous_lift H _ _ ((h.continuous_weylDenominator_of_isExpLieSubgroup hH).comp continuous_snd)

/-- The absolute transverse denominator as a measure density on the quotient. -/
def subgroupOrbitDensity (q : ConjugationQuotient H) : ℝ≥0∞ :=
  ENNReal.ofReal |h.subgroupOrbitDenominator hH q|

@[simp] theorem subgroupOrbitDensity_mk (x : G) (u : H) :
    h.subgroupOrbitDensity hH (ConjugationQuotient.mk H x u) =
      ENNReal.ofReal |h.weylDenominator W (u : G)| :=
  rfl

theorem measurable_subgroupOrbitDensity :
    Measurable (h.subgroupOrbitDensity hH) :=
  (ENNReal.continuous_ofReal.comp (h.continuous_subgroupOrbitDenominator hH).abs).measurable

end Denominator

section ChartMeasure

variable {B : Type*} [MeasurableSpace B] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [MeasurableSpace H] [BorelSpace H]
  (μG : Measure G) [μG.IsMulLeftInvariant] [μG.IsMulRightInvariant]
  (μH : Measure H) [SFinite μH] [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
  (τ : Measure B) [SFinite τ] (β : B → G) (hβ : Measurable β)
  (hμG : μG = Measure.map (fun z : H × B => (z.1 : G) * β z.2) (μH.prod τ))

include hβ hμG in
/-- In a quotient chart with injective ambient conjugation chart, the quotient
measure weighted by the transverse denominator gives ambient Haar measure of
the image. -/
theorem measure_subgroupOrbitChart_image (hp : ∀ z, p (p z) = p z) (hWp : ∀ z ∈ W, p z = z)
    {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hUD : h.HasUniqueDecomposition b p H (sliceBox b p r r₀)) (g₀ : G) (u₀ : H)
    {κ : ℝ} (hκ : 0 ≤ κ) (eΘ : OpenPartialHomeomorph (Fin d → ℝ) G)
    (hVe : sliceBox b p r r₀ ⊆ eΘ.source) (hΘe : EqOn eΘ (h.translationChart b p) eΘ.source)
    (hΘd : IsChartDensity μG (h.translationChart b p) (sliceBox b p r r₀)
      (fun v => κ * |(leftJacobian b (h.translationChart b p) v).det|))
    (hΨd : IsChartDensity μG (h.conjugationChart b p u₀) (sliceBox b p r r₀)
      (fun v => κ * |(leftJacobian b (h.conjugationChart b p u₀) v).det|))
    (hΨinj : InjOn (h.conjugationChart b p u₀) (sliceBox b p r r₀))
    {A : Set (ConjugationQuotient H)} (hA : MeasurableSet A)
    (hAs : A ⊆ h.subgroupOrbitChart b hpW hH g₀ u₀ '' sliceBox b p r r₀) :
    ((factorizationMeasure H μH τ β).withDensity (h.subgroupOrbitDensity hH)) A =
      μG (conjugate H '' A) := by
  let V := sliceBox b p r r₀
  let Θ := h.translationChart b p
  let Ψ := h.conjugationChart b p (u₀ : G)
  let C := h.subgroupOrbitChart b hpW hH g₀ u₀
  let F : ConjugationQuotient H → ℝ≥0∞ := A.indicator (h.subgroupOrbitDensity hH)
  have hVo : IsOpen V := isOpen_sliceBox b r r₀
  have hCm : Measurable C := (h.continuous_subgroupOrbitChart b hpW hH g₀ u₀).measurable
  have hFm : Measurable F := (h.measurable_subgroupOrbitDensity hH).indicator hA
  have hF : ∀ q ∉ C '' V, F q = 0 :=
    fun q hq => indicator_of_notMem (fun hqA => hq (hAs hqA)) _
  obtain ⟨f₀, hf₀m, hf₀, hf₀'⟩ := exists_measurable_comp_eq eΘ hVo hVe (hFm.comp hCm)
  have hΘV : eΘ '' V = Θ '' V := (hΘe.mono hVe).image_eq
  have hf₀Θ : ∀ v ∈ V, f₀ (Θ v) = F (C v) := by
    intro v hv
    change f₀ (h.translationChart b p v) = _
    rw [← hΘe (hVe hv), hf₀ v hv]
    rfl
  have hf₀Θ' : ∀ g ∉ Θ '' V, f₀ g = 0 :=
    fun g hg => hf₀' g (by rwa [hΘV])
  have hν : ((factorizationMeasure H μH τ β).withDensity (h.subgroupOrbitDensity hH)) A =
      ∫⁻ q, F q ∂factorizationMeasure H μH τ β := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  rw [hν, h.lintegral_factorizationMeasure_subgroupOrbitChart b hpW hH μG μH τ β hβ hμG
    hp hr hr₀ hUD g₀ u₀ hFm hF hf₀m hf₀Θ hf₀Θ']
  have hΘo : IsOpen (Θ '' V) := hΘV ▸ eΘ.isOpen_image_of_subset_source hVo hVe
  have hsupport : ∫⁻ g, f₀ g ∂μG = ∫⁻ g in Θ '' V, f₀ g ∂μG := by
    rw [← lintegral_indicator hΘo.measurableSet]
    apply lintegral_congr
    intro g
    by_cases hg : g ∈ Θ '' V
    · rw [indicator_of_mem hg]
    · rw [indicator_of_notMem hg, hf₀Θ' g hg]
  have hΘval : ContDiff ℝ 1 (fun w => (((Θ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_translationChart b p
  have hΘm : Measurable Θ := (isEmbedding_coe_coe.continuous_iff.2 hΘval.continuous).measurable
  have hΘinj : InjOn Θ V := (eΘ.injOn.mono hVe).congr (hΘe.mono hVe)
  let JΘ : (Fin d → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (κ * |(leftJacobian b Θ v).det|)
  let JΨ : (Fin d → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (κ * |(leftJacobian b Ψ v).det|)
  have hJΘ : Measurable JΘ :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (continuous_det_leftJacobian b hΘval).abs.measurable)
  rw [hsupport, hΘd.restrict_image_eq_map hVo.measurableSet hΘinj hΘm, lintegral_map hf₀m hΘm]
  change ∫⁻ v, f₀ (Θ v) ∂((volume.restrict V).withDensity JΘ) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hJΘ (g := fun v => f₀ (Θ v)) (hf₀m.comp hΘm)]
  have hint : ∀ v ∈ V, (JΘ * (fun w => f₀ (Θ w))) v = (C ⁻¹' A).indicator JΨ v := by
    intro v hv
    rw [Pi.mul_apply, hf₀Θ v hv]
    by_cases hvA : C v ∈ A
    · rw [show F (C v) = h.subgroupOrbitDensity hH (C v) from indicator_of_mem hvA _,
        indicator_of_mem (show v ∈ C ⁻¹' A from hvA)]
      simp only [C, subgroupOrbitChart, subgroupOrbitDensity_mk, JΘ, JΨ, Θ, Ψ]
      rw [← ENNReal.ofReal_mul (mul_nonneg hκ (abs_nonneg _)),
        h.det_leftJacobian_conjugationChart_eq_weylDenominator b hpW hH hWp, abs_mul]
      congr 1
      ring
    · rw [show F (C v) = 0 from indicator_of_notMem hvA _,
        indicator_of_notMem (show v ∉ C ⁻¹' A from hvA), mul_zero]
  rw [setLIntegral_congr_fun hVo.measurableSet hint, lintegral_indicator (hCm hA),
    Measure.restrict_restrict (hCm hA),
    ← hΨd _ inter_subset_right ((hCm hA).inter hVo.measurableSet) (hΨinj.mono inter_subset_right)]
  let S := Ψ '' (C ⁻¹' A ∩ V)
  have him : conjugate H '' A = (fun g => g₀ * g * g₀⁻¹) ⁻¹' S := by
    ext g
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hAs hq
      refine ⟨v, ⟨hq, hv⟩, ?_⟩
      change Ψ v = g₀ * conjugate H (C v) * g₀⁻¹
      rw [h.conjugate_subgroupOrbitChart b hpW hH]
      change Ψ v = g₀ * (g₀⁻¹ * Ψ v * g₀) * g₀⁻¹
      group
    · rintro ⟨v, ⟨hvA, -⟩, hg⟩
      refine ⟨C v, hvA, ?_⟩
      rw [h.conjugate_subgroupOrbitChart b hpW hH]
      change g₀⁻¹ * Ψ v * g₀ = g
      change Ψ v = g₀ * g * g₀⁻¹ at hg
      rw [hg]
      group
  change μG S = _
  rw [him]
  calc
    μG S = μG ((fun g => g * g₀⁻¹) ⁻¹' S) := (measure_preimage_mul_right μG g₀⁻¹ S).symm
    _ = _ := (measure_preimage_mul μG g₀ _).symm

variable [μG.IsHaarMeasure]

omit [μG.IsMulLeftInvariant] in
include b hpW hβ hμG in
/-- A nonzero transverse denominator gives an open neighbourhood on which the
weighted quotient measure pushes forward to ambient Haar measure. -/
theorem exists_subgroupOrbit_pushforward (hWp : ∀ z ∈ W, p z = z) (g₀ : G) (u₀ : H)
    (hu₀ : h.weylDenominator W (u₀ : G) ≠ 0) :
    ∃ S : Set (ConjugationQuotient H), ConjugationQuotient.mk H g₀ u₀ ∈ S ∧ IsOpen S ∧
      IsOpenEmbedding (fun z : S => conjugate H z) ∧
      ((((factorizationMeasure H μH τ β).withDensity (h.subgroupOrbitDensity hH)).restrict S).map
        (conjugate H)) = μG.restrict (conjugate H '' S) := by
  let Θ := h.translationChart b p
  let Ψ := h.conjugationChart b p (u₀ : G)
  let C := h.subgroupOrbitChart b hpW hH g₀ u₀
  have hp : ∀ z, p (p z) = p z := fun z => hWp _ (hpW z)
  have hΘval : ContDiff ℝ 1 (fun w => (((Θ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_translationChart b p
  have hΨval : ContDiff ℝ 1 (fun w => (((Ψ w : G) : 𝔸ˣ) : 𝔸)) :=
    h.contDiff_val_conjugationChart b p _
  have hΘ₀ : (leftJacobian b Θ 0).det ≠ 0 := h.det_leftJacobian_translationChart_zero b hp
  have hΨ₀ : (leftJacobian b Ψ 0).det ≠ 0 := by
    change (leftJacobian b (h.conjugationChart b p u₀) 0).det ≠ 0
    rw [h.det_leftJacobian_conjugationChart_eq_weylDenominator b hpW hH hWp,
      h.subgroupSliceExp_zero b hpW hH, mul_one]
    exact mul_ne_zero hu₀ hΘ₀
  obtain ⟨eΘ, h0Θ, hΘe⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b hΘval hΘ₀
  obtain ⟨eΨ, h0Ψ, hΨe⟩ := h.exists_openPartialHomeomorph_of_det_ne_zero b hΨval hΨ₀
  obtain ⟨κ, hκ, hchart⟩ := h.exists_isChartDensity_leftJacobian μG b
  obtain ⟨VΘ, -, hVΘo, h0VΘ, hΘd⟩ := hchart Θ univ isOpen_univ hΘval.contDiffOn 0 trivial
  obtain ⟨VΨ, -, hVΨo, h0VΨ, hΨd⟩ := hchart Ψ univ isOpen_univ hΨval.contDiffOn 0 trivial
  let U := (eΘ.source ∩ eΨ.source) ∩ (VΘ ∩ VΨ)
  have hUo : IsOpen U := (eΘ.open_source.inter eΨ.open_source).inter (hVΘo.inter hVΨo)
  have hinjΘ : InjOn Θ U :=
    (eΘ.injOn.mono fun _ hv => hv.1.1).congr (hΘe.mono fun _ hv => hv.1.1)
  obtain ⟨r, r₀, hr, hrr, hbox, hUD⟩ := h.exists_subgroup_sliceBox_hasUniqueDecomposition b
    hpW hH hp hWp (hUo.mem_nhds ⟨⟨h0Θ, h0Ψ⟩, ⟨h0VΘ, h0VΨ⟩⟩) hinjΘ
  have hr₀ := hr.trans_le hrr
  let V := sliceBox b p r r₀
  have hVU : V ⊆ U := fun _ hv => hbox ⟨hv.1.trans_le hrr, hv.2⟩
  have hVΘ : V ⊆ eΘ.source := fun v hv => (hVU hv).1.1
  have hVΨ : V ⊆ eΨ.source := fun v hv => (hVU hv).1.2
  have hΨinj : InjOn Ψ V := (eΨ.injOn.mono hVΨ).congr (hΨe.mono hVΨ)
  have hS : IsOpen (C '' V) :=
    h.isOpen_subgroupOrbitChart_image b hpW hH hp hr hr₀ hUD g₀ u₀ eΘ hVΘ hΘe
  have hΦm : Measurable (conjugate H) := (continuous_conjugate H).measurable
  refine ⟨C '' V, ?_, hS,
    h.isOpenEmbedding_conjugate_subgroupOrbitChart b hpW hH g₀ u₀
      (isOpen_sliceBox b r r₀) eΨ hVΨ hΨe, ?_⟩
  · refine ⟨0, ?_, h.subgroupOrbitChart_zero b hpW hH g₀ u₀⟩
    simp [V, sliceBox, hr, hr₀]
  · ext A hA
    rw [Measure.map_apply hΦm hA, Measure.restrict_apply (hΦm hA), Measure.restrict_apply hA]
    refine (h.measure_subgroupOrbitChart_image b hpW hH μG μH τ β hβ hμG hp hWp hr hr₀ hUD
      g₀ u₀ hκ.le eΘ hVΘ hΘe (hΘd.mono fun v hv => (hVU hv).2.1)
      (hΨd.mono fun v hv => (hVU hv).2.2) hΨinj
      ((hΦm hA).inter hS.measurableSet) inter_subset_right).trans ?_
    congr 1
    rw [inter_comm, image_inter_preimage, inter_comm]

end ChartMeasure

end IsExpLieAlgebra

end Langlands.LinearLieGroup
