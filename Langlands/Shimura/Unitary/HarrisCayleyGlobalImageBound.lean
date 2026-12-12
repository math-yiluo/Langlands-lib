import Langlands.Analysis.LocalizedImageIntegral
import Langlands.Shimura.Unitary.HarrisCayleyImageBound
import Batteries.Tactic.OpenPrivate

/-! # A global image bound from centered Harris Cayley Jacobians -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis Langlands.LinearLieGroup
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I} {E : Type*}

local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "S" => HarrisUnitaryLieModel (r + 1) I d
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ S))
local notation "point" => harrisCayleyPoint (r + 1) I d
local notation "coord" => harrisCayleyCoord (r + 1) I d
local notation "domain" => harrisCayleyDomain (r + 1) I d
local notation "V" => (F × E)
local notation "X" => (G × E)
local notation "B[" ε "]" => Set.prod (Metric.ball (0 : F) ε) (univ : Set E)
local notation "U[" q "," ε "]" => Set.prod (harrisCayleyTranslatePatch q ε) (univ : Set E)
local notation "p" => (harrisProductCayleyPoint : G → V → X)
local notation "w" => (harrisProductCayleyDensity : V → ℝ≥0∞)

/-- Inverse coordinates for a translated product Cayley chart. -/
def harrisProductCayleyCoord (q : G) (y : X) : V := (coord (q⁻¹ * y.1), y.2)

local notation "c" => (harrisProductCayleyCoord : G → X → V)

private theorem productCayley_point_coord (q : G) {ε : ℝ} (hB : Metric.ball (0 : F) ε ⊆ domain)
    {y : X} (hy : y ∈ U[q, ε]) : p q (c q y) = y := by
  have hg := (harrisCayleyTranslateChart q hB).apply_symm_apply ⟨y.1, hy.1⟩
  exact Prod.ext (congrArg Subtype.val hg) rfl

private theorem productCayley_coord_mem (q : G) {ε : ℝ} (hB : Metric.ball (0 : F) ε ⊆ domain)
    {y : X} (hy : y ∈ U[q, ε]) : c q y ∈ B[ε] :=
  ⟨((harrisCayleyTranslateChart q hB).symm ⟨y.1, hy.1⟩).property, mem_univ _⟩

private theorem productCayley_coord_self (y : X) : c y.1 y = (0, y.2) := by
  have hone : coord (1 : G) = 0 := by
    rw [← harrisCayleyPoint_zero, harrisCayleyCoord_point zero_mem_harrisCayleyDomain]
  exact Prod.ext (by change coord (y.1⁻¹ * y.1) = 0; rw [inv_mul_cancel, hone]) rfl

private theorem productCayley_point_center (y : X) : p y.1 (0, y.2) = y := by
  exact Prod.ext (by change y.1 * point 0 = y.1; rw [harrisCayleyPoint_zero, mul_one]) rfl

section Topology

variable [TopologicalSpace E]

private theorem continuousOn_productCayleyPoint (q : G) {ε : ℝ}
    (hB : Metric.ball (0 : F) ε ⊆ domain) : ContinuousOn (p q) (B[ε]) :=
  (continuousOn_const.mul (continuousOn_harrisCayleyPoint.comp continuous_fst.continuousOn
    (fun _ hx => hB hx.1))).prodMk continuous_snd.continuousOn

private theorem continuousOn_productCayleyCoord (q : G) {ε : ℝ}
    (hB : Metric.ball (0 : F) ε ⊆ domain) : ContinuousOn (c q) (U[q, ε]) := by
  refine (continuousOn_harrisCayleyCoord.comp
    (continuous_const.mul continuous_fst).continuousOn ?_).prodMk continuous_snd.continuousOn
  rintro y ⟨hy, -⟩
  obtain ⟨x, hx, heq⟩ := hy
  change point x = q⁻¹ * y.1 at heq
  change q⁻¹ * y.1 ∈ _
  rw [← heq]
  exact isUnit_harrisUnitaryMatrix_harrisCayleyPoint_add_one (hB hx)

end Topology

private theorem mul_mem_cayleyTarget (q : G) {ε : ℝ} {y : X}
    (hB : Metric.ball (0 : F) ε ⊆ domain) (hy : y ∈ U[q, ε]) :
    q⁻¹ * y.1 ∈ harrisCayleyTarget (r := r) (I := I) (d := d) := by
  obtain ⟨x, hx, heq⟩ := hy.1
  change point x = q⁻¹ * y.1 at heq
  rw [← heq]
  exact isUnit_harrisUnitaryMatrix_harrisCayleyPoint_add_one (hB hx)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem productCayleyTransition (q q' : G) (x : V)
    (hx : x.1 ∈ domain) (hy : (q'⁻¹ * q) * point x.1 ∈
      harrisCayleyTarget (r := r) (I := I) (d := d)) :
    ∃ L : V →L[ℝ] V, HasFDerivAt (c q' ∘ p q) L x ∧
      ENNReal.ofReal |L.det| * w (c q' (p q x)) = w x := by
  let t := harrisCayleyLeftTransition (q'⁻¹ * q)
  let D := fderiv ℝ t x.1
  have h := harrisCayleyTranslationJacobian (q'⁻¹ * q) x.1 hx hy
  have hT : (c q' ∘ p q) = Prod.map t id := by
    funext y
    apply Prod.ext
    · change coord (q'⁻¹ * (q * point y.1)) = coord ((q'⁻¹ * q) * point y.1)
      rw [mul_assoc]
    · rfl
  refine ⟨D.prodMap (1 : E →L[ℝ] E), ?_, ?_⟩
  · rw [hT]
    exact HasFDerivAt.prodMap x h.1.hasFDerivAt (hasFDerivAt_id x.2)
  · have hdet : (D.prodMap (1 : E →L[ℝ] E)).det = D.det := by
      change (D.toLinearMap.prodMap (LinearMap.id : Module.End ℝ E)).det = D.toLinearMap.det
      rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
    rw [hdet]
    change ENNReal.ofReal |D.det| * ENNReal.ofReal (harrisCayleyHaarDensity ((c q' ∘ p q) x).1) =
      ENNReal.ofReal (harrisCayleyHaarDensity x.1)
    rw [hT]
    exact h.2

/-- The coordinate expression of a product map in charts centered at a point
and its image. -/
def harrisCenteredCayleyMap (T : X → X) (y : X) : V → V := c (T y).1 ∘ T ∘ p y.1

set_option maxHeartbeats 600000 in
private theorem fixed_productCayley_fderiv (T : X → X) {s : Set X} (hs : IsOpen s)
    (hT : ContinuousOn T s) {ε : ℝ} (hε : 0 < ε) (hB : Metric.ball (0 : F) ε ⊆ domain)
    (q q' : G) {x : V} (hx : x ∈ B[ε]) (hy : p q x ∈ s) (hTy : T (p q x) ∈ U[q', ε])
    (L : V →L[ℝ] V) (hL : HasFDerivAt (harrisCenteredCayleyMap T (p q x)) L (0, x.2)) :
    ∃ A : V →L[ℝ] V, HasFDerivAt (c q' ∘ T ∘ p q) A x ∧
      ENNReal.ofReal |A.det| * w (c q' (T (p q x))) = w x * ENNReal.ofReal |L.det| := by
  let y := p q x
  let z := T y
  let u := c y.1 ∘ p q
  let t := harrisCenteredCayleyMap T y
  let a := c q' ∘ p z.1
  have hU (q₀ : G) : IsOpen (U[q₀, ε]) :=
    (isOpen_harrisCayleyTranslatePatch q₀ hB).prod isOpen_univ
  have hyU : y ∈ U[y.1, ε] := ⟨mem_harrisCayleyTranslatePatch y.1 hε, mem_univ _⟩
  have hzU : z ∈ U[z.1, ε] := ⟨mem_harrisCayleyTranslatePatch z.1 hε, mem_univ _⟩
  have hu : u x = (0, x.2) := productCayley_coord_self y
  have hty : t (u x) = (0, z.2) := by
    rw [hu]
    change c z.1 (T (p y.1 (0, y.2))) = _
    rw [productCayley_point_center y, productCayley_coord_self z]
  have hsource : (y.1⁻¹ * q) * point x.1 ∈ harrisCayleyTarget (r := r) (I := I) (d := d) := by
    rw [mul_assoc]
    change y.1⁻¹ * y.1 ∈ _
    rw [inv_mul_cancel]
    exact isUnit_one_add_one
  have htarget : (q'⁻¹ * z.1) * point (0 : F) ∈
      harrisCayleyTarget (r := r) (I := I) (d := d) := by
    rw [harrisCayleyPoint_zero, mul_one]
    exact mul_mem_cayleyTarget q' (y := z) hB hTy
  obtain ⟨D, hD, hDw⟩ := productCayleyTransition q y.1 x (hB hx.1) hsource
  obtain ⟨A, hA, hAw⟩ := productCayleyTransition z.1 q' (0, z.2)
    zero_mem_harrisCayleyDomain htarget
  have htD : HasFDerivAt t L (u x) := by rw [hu]; exact hL
  have haD : HasFDerivAt a A (t (u x)) := by rw [hty]; exact hA
  have hpx : ContinuousAt (p q) x :=
    (continuousOn_productCayleyPoint q hB x hx).continuousAt
      (((Metric.isOpen_ball).prod isOpen_univ).mem_nhds hx)
  have hTpx : ContinuousAt (T ∘ p q) x :=
    ContinuousAt.comp (f := p q) ((hT y hy).continuousAt (hs.mem_nhds hy)) hpx
  have hEq : a ∘ (t ∘ u) =ᶠ[𝓝 x] c q' ∘ T ∘ p q := by
    filter_upwards [hpx ((hU y.1).mem_nhds hyU), hTpx ((hU z.1).mem_nhds hzU)] with x' h₁ h₂
    change c q' (p z.1 (c z.1 (T (p y.1 (c y.1 (p q x')))))) = c q' (T (p q x'))
    have h₂' : T (p q x') ∈ U[z.1, ε] := h₂
    rw [productCayley_point_coord y.1 hB h₁, productCayley_point_coord z.1 hB h₂']
  have hcomp := haD.comp x (htD.comp x hD)
  refine ⟨A.comp (L.comp D), hcomp.congr_of_eventuallyEq hEq.symm, ?_⟩
  have hdet : (A.comp (L.comp D)).det = A.det * (L.det * D.det) := by
    change (A.toLinearMap.comp (L.toLinearMap.comp D.toLinearMap)).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
  have hAw' : ENNReal.ofReal |A.det| * w (c q' z) = w (0, z.2) := by
    simpa only [productCayley_point_center z] using hAw
  change ENNReal.ofReal |(A.comp (L.comp D)).det| * w (c q' z) = _
  rw [hdet, abs_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
  calc
    _ = (ENNReal.ofReal |A.det| * w (c q' z)) *
        (ENNReal.ofReal |D.det| * ENNReal.ofReal |L.det|) := by
      rw [mul_assoc, mul_comm (ENNReal.ofReal |L.det| * ENNReal.ofReal |D.det|),
        ← mul_assoc, mul_comm (ENNReal.ofReal |L.det|)]
    _ = w x * ENNReal.ofReal |L.det| := by
      rw [hAw', ← mul_assoc, mul_comm (w (0, z.2)) (ENNReal.ofReal |D.det|)]
      have hzero : w (0, z.2) = w (u x) := by rw [hu]; rfl
      have hDw' : ENNReal.ofReal |D.det| * w (u x) = w x := hDw
      rw [hzero, hDw']

variable [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
  [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]

/-- A bound for the centered Jacobian on an open source controls the
product Haar integral on its image. -/
def HarrisCayleyGlobalImageBoundStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 1) I d)›;
  have := ‹IsAddHaarMeasure (volume : Measure E)›;
  have := ‹BorelSpace E›;
  have := ‹FiniteDimensional ℝ E›;
  ∀ (μ : Measure G), μ.IsHaarMeasure → ∀ (T : X → X) (s : Set X)
    (L : X → V →L[ℝ] V) (J : X → ℝ≥0∞), IsOpen s → ContinuousOn T s →
    (∀ y ∈ s, HasFDerivAt (harrisCenteredCayleyMap T y) (L y) (0, y.2) ∧
      ENNReal.ofReal |(L y).det| ≤ J y) →
    ∀ g : X → ℝ≥0∞, Measurable g →
      (∫⁻ y in T '' s, g y ∂μ.prod volume) ≤ ∫⁻ y in s, J y * g (T y) ∂μ.prod volume

set_option maxHeartbeats 1000000 in
theorem harrisCayleyGlobalImageBound : HarrisCayleyGlobalImageBoundStatement
    (r := r) (I := I) (d := d) (E := E) := by
  intro μ hμ T s L J hs hT hL g hg
  classical
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  obtain ⟨ε, hε, hB, hchart⟩ := harrisCayleyImageBound
    (r := r) (I := I) (d := d) (E := E) μ hμ
  have hU (q₀ : G) : IsOpen (U[q₀, ε]) :=
    (isOpen_harrisCayleyTranslatePatch q₀ hB).prod isOpen_univ
  apply localizedImageIntegral (μ.prod volume) (μ.prod volume) T s g (fun y => J y * g (T y))
    hs.measurableSet
  intro y hy
  let q := y.1
  let q' := (T y).1
  let N := U[q, ε] ∩ (s ∩ T ⁻¹' U[q', ε])
  have hN : IsOpen N := (hU q).inter (hT.isOpen_inter_preimage hs (hU q'))
  have hyN : y ∈ N := ⟨⟨mem_harrisCayleyTranslatePatch q hε, mem_univ _⟩, hy,
    ⟨mem_harrisCayleyTranslatePatch q' hε, mem_univ _⟩⟩
  refine ⟨N, hN, hyN, fun a ha ham => ?_⟩
  have haU : a ⊆ U[q, ε] := fun x hx => (ha hx).2.1
  have has : a ⊆ s := fun x hx => (ha hx).1
  have haT : MapsTo T a (U[q', ε]) := fun x hx => (ha hx).2.2.2
  let B₀ := B[ε] ∩ p q ⁻¹' a
  let Φ := c q' ∘ T ∘ p q
  have hp : ContinuousOn (p q) B₀ :=
    (continuousOn_productCayleyPoint q hB).mono inter_subset_left
  have hΦ : ContinuousOn Φ B₀ :=
    (continuousOn_productCayleyCoord q' hB).comp
      (hT.comp hp (fun _ hx => has hx.2)) (fun _ hx => haT hx.2)
  have hb : MeasurableSet (B[ε]) := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hpM : Measurable ((B[ε]).domRestrict (p q)) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_productCayleyPoint q hB)).measurable
  have hb₀ : MeasurableSet B₀ := by
    have h := (MeasurableEmbedding.subtype_coe hb).measurableSet_image.2 (hpM ham)
    have he : (Subtype.val : B[ε] → V) '' ((B[ε]).domRestrict (p q) ⁻¹' a) = B₀ := by
      ext x
      constructor
      · rintro ⟨⟨z, hz⟩, hza, rfl⟩
        exact ⟨hz, hza⟩
      · rintro ⟨hx, hxa⟩
        exact ⟨⟨x, hx⟩, hxa, rfl⟩
    rwa [he] at h
  let A := B₀.piecewise Φ (fun _ => 0)
  have hA : Measurable A := hΦ.measurable_piecewise continuous_const.continuousOn hb₀
  have hder (x : B₀) := fixed_productCayley_fderiv T hs hT hε hB q q' x.property.1
    (has x.property.2) (haT x.property.2) (L (p q x.val)) (hL (p q x.val) (has x.property.2)).1
  choose D hD hdet using hder
  let D' (x : V) := if h : x ∈ B₀ then D ⟨x, h⟩ else 0
  refine hchart q q' T a A D' J ham haU hA (fun x hx => ?_) g hg
  have hAx : A x = Φ x := piecewise_eq_of_mem B₀ _ _ hx
  have hD' : D' x = D ⟨x, hx⟩ := dite_eq_left hx
  rw [hAx, hD']
  refine ⟨productCayley_coord_mem q' hB (haT hx.2),
    productCayley_point_coord q' hB (haT hx.2), ?_, ?_⟩
  · exact (hD ⟨x, hx⟩).hasFDerivWithinAt.congr (fun z hz => piecewise_eq_of_mem B₀ _ _ hz) hAx
  · change ENNReal.ofReal |(D ⟨x, hx⟩).det| * w (c q' (T (p q x))) ≤ _
    rw [hdet ⟨x, hx⟩]
    exact mul_le_mul_right (hL (p q x) (has hx.2)).2 _

end Langlands.Shimura
