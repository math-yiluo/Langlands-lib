import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde
import Langlands.Representation.RealReductive.UnitaryRegularOrbitalIntegral
import Langlands.Representation.RealReductive.UnitaryTorusMass
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exponential transport of unitary test functions at the identity -/

open Filter Function Matrix MeasureTheory Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator Real

namespace Langlands.RealReductive

noncomputable section

section Resolvent

variable {R : Type*} [Ring R] [Algebra ℝ R]

private def segmentShift (Y : R) (t : ℝ) : R :=
  1 + t • (Y - 1)

/-- The integrand for the logarithm along the affine segment from the identity. -/
def unitarySegmentResolvent (Y : R) (t : ℝ) : R :=
  (Y - 1) * Ring.inverse (segmentShift Y t)

private theorem map_segmentShift {S : Type*} [Ring S] [Algebra ℝ S] (φ : R →ₐ[ℝ] S)
    (Y : R) (t : ℝ) : φ (segmentShift Y t) = segmentShift (φ Y) t := by
  simp [segmentShift]

private theorem map_unitarySegmentResolvent {S : Type*} [Ring S] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) {Y : R} {t : ℝ} (h : IsUnit (segmentShift Y t)) :
    φ (unitarySegmentResolvent Y t) = unitarySegmentResolvent (φ Y) t := by
  rw [unitarySegmentResolvent, map_mul, h.map_ringInverse φ, map_segmentShift,
    map_sub, map_one, unitarySegmentResolvent]

end Resolvent

private theorem continuousOn_unitarySegmentResolvent {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    ContinuousOn (fun z : R × ℝ => unitarySegmentResolvent z.1 z.2)
      {z | IsUnit (segmentShift z.1 z.2)} := by
  intro z hz
  have h : IsUnit (segmentShift z.1 z.2) := hz
  have hshift : Continuous (fun z : R × ℝ => segmentShift z.1 z.2) := by
    unfold segmentShift
    fun_prop
  have hinv : ContinuousAt (Ring.inverse : R → R) (segmentShift z.1 z.2) := by
    simpa only [h.unit_spec] using (analyticAt_inverse (𝕜 := ℝ) h.unit).continuousAt
  have hinvcomp : ContinuousAt (fun w : R × ℝ => Ring.inverse (segmentShift w.1 w.2)) z :=
    ContinuousAt.comp (f := fun w : R × ℝ => segmentShift w.1 w.2) hinv hshift.continuousAt
  exact ((continuous_fst.sub continuous_const).continuousAt.mul
    hinvcomp).continuousWithinAt

private theorem half_le_segmentShift_re {z : ℂ} (hz : 1 / 2 ≤ z.re)
    {t : ℝ} (ht : t ∈ Icc 0 1) : 1 / 2 ≤ (segmentShift z t).re := by
  have he : (segmentShift z t).re = 1 - t + t * z.re := by
    simp [segmentShift]
    ring
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hz ht.1
  linarith [ht.2]

private theorem isUnit_segmentShift_complex {z : ℂ} (hz : 1 / 2 ≤ z.re)
    {t : ℝ} (ht : t ∈ Icc 0 1) : IsUnit (segmentShift z t) := by
  apply isUnit_iff_ne_zero.mpr
  have h := half_le_segmentShift_re hz ht
  intro he
  rw [he, Complex.zero_re] at h
  norm_num at h

private theorem continuousOn_unitarySegmentResolvent_circle (z : ℂ) (hz : 1 / 2 ≤ z.re) :
    ContinuousOn (unitarySegmentResolvent z) (Icc 0 1) :=
  continuousOn_unitarySegmentResolvent.comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => isUnit_segmentShift_complex hz ht)

private theorem integral_unitarySegmentResolvent_circle {a : ℝ} (ha : |a| < π)
    (hz : 1 / 2 ≤ (circlePoint a).re) :
    ∫ t in (0 : ℝ)..1, unitarySegmentResolvent (circlePoint a) t = (a : ℂ) * Complex.I := by
  let z := circlePoint a
  let u := segmentShift z
  let L : ℝ → ℂ := Complex.log ∘ u
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt L (unitarySegmentResolvent z t) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hu : HasDerivAt u (z - 1) t := by
      change HasDerivAt (fun x : ℝ => 1 + x • (z - 1)) (z - 1) t
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id t).smul_const (z - 1)).const_add 1
    have hpos : 0 < (u t).re := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (half_le_segmentShift_re hz ht')
    have hlog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))).hasFDerivAt
    have hcomp := (hlog.restrictScalars ℝ).comp_hasDerivAt t hu
    simpa [L, unitarySegmentResolvent, Ring.inverse_eq_inv, u, mul_comm] using hcomp
  have hi : IntervalIntegrable (unitarySegmentResolvent z) volume 0 1 :=
    (continuousOn_unitarySegmentResolvent_circle z hz).intervalIntegrable_of_Icc zero_le_one
  change (∫ t in (0 : ℝ)..1, unitarySegmentResolvent z t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hu0 : u 0 = 1 := by simp [u, segmentShift]
  have hu1 : u 1 = z := by simp [u, segmentShift]
  have hs : L 1 - L 0 = Complex.log z := by
    change Complex.log (u 1) - Complex.log (u 0) = _
    rw [hu1, hu0, Complex.log_one, sub_zero]
  rw [hs]
  change Complex.log (Complex.exp ((a : ℂ) * Complex.I)) = _
  apply Complex.log_exp
  · simpa using (abs_lt.mp ha).1
  · simpa using (abs_lt.mp ha).2.le

private theorem isUnit_pi_of_forall {I : Type*} {R : I → Type*} [∀ i, Monoid (R i)]
    {x : ∀ i, R i} (hx : ∀ i, IsUnit (x i)) : IsUnit x := by
  let u (i : I) := (hx i).unit
  refine ⟨⟨x, fun i => ↑((u i)⁻¹), ?_, ?_⟩, rfl⟩
  · funext i
    change x i * ↑((u i)⁻¹) = 1
    rw [← (hx i).unit_spec, Units.mul_inv]
  · funext i
    change ↑((u i)⁻¹) * x i = 1
    rw [← (hx i).unit_spec, Units.inv_mul]

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "A" => ProductMatrices ι n
local notation "B" => (ι → Fin n → ℂ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "Angles" => TorusAngles ι n

private def unitaryDiagonalAlgHom : B →ₐ[ℝ] A :=
  AlgHom.pi fun i => (Matrix.diagonalAlgHom (n := Fin n) (α := ℂ) ℝ).comp
    (Pi.evalAlgHom ℝ _ i)

private def unitaryMatrixConjugation (u : Aˣ) : A ≃ₐ[ℝ] A :=
  MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct u⁻¹)

set_option maxHeartbeats 600000 in
private theorem integral_unitarySegmentResolvent_conjugate (u : Aˣ) (θ : Angles)
    (hθ : ∀ i k, |θ (i, k)| < π ∧ 1 / 2 ≤ (circlePoint (θ (i, k))).re) :
    (∫ t in (0 : ℝ)..1, unitarySegmentResolvent
      ((↑u⁻¹ : A) * angleMatrices ι n θ * ↑u) t) =
      (↑u⁻¹ : A) * torusAngleMap ι n θ * ↑u := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let z : B := fun i k => circlePoint (θ (i, k))
  let e (i : ι) (k : Fin n) : B →ₐ[ℝ] ℂ :=
    (Pi.evalAlgHom ℝ (fun _ : Fin n => ℂ) k).comp (Pi.evalAlgHom ℝ _ i)
  let φ : B →ₐ[ℝ] A := (unitaryMatrixConjugation u).toAlgHom.comp unitaryDiagonalAlgHom
  let L : B →L[ℝ] A := φ.toLinearMap.toContinuousLinearMap
  let f := unitarySegmentResolvent z
  have hunit (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : IsUnit (segmentShift z t) := by
    refine isUnit_pi_of_forall fun i => isUnit_pi_of_forall fun k => ?_
    exact isUnit_segmentShift_complex (hθ i k).2 (by simpa only [uIcc_of_le zero_le_one] using ht)
  have hfc : ContinuousOn f (uIcc (0 : ℝ) 1) :=
    continuousOn_unitarySegmentResolvent.comp (continuous_const.prodMk continuous_id).continuousOn
      hunit
  have hfI : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable
  have hfInt : (∫ t in (0 : ℝ)..1, f t) = fun i k => (θ (i, k) : ℂ) * Complex.I := by
    funext i k
    let l : B →L[ℝ] ℂ := (e i k).toLinearMap.toContinuousLinearMap
    change l (∫ t in (0 : ℝ)..1, f t) = _
    rw [← l.intervalIntegral_comp_comm hfI]
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans
      (integral_unitarySegmentResolvent_circle (hθ i k).1 (hθ i k).2)
    exact map_unitarySegmentResolvent (e i k) (hunit t ht)
  change (∫ t in (0 : ℝ)..1, unitarySegmentResolvent (φ z) t) =
    L (fun i k => (θ (i, k) : ℂ) * Complex.I)
  calc
    _ = ∫ t in (0 : ℝ)..1, L (f t) :=
      intervalIntegral.integral_congr fun t ht => (map_unitarySegmentResolvent φ (hunit t ht)).symm
    _ = _ := (L.intervalIntegral_comp_comm hfI).trans (congrArg L hfInt)

set_option maxHeartbeats 600000 in
omit [Fintype ι] in
private theorem det_unitaryMatrixConjugation (u : Aˣ) (Y : A) (i : ι) :
    ((unitaryMatrixConjugation u Y) i).det = (Y i).det := by
  let v : Matˣ := Units.map (Pi.evalRingHom (fun _ : ι => Mat) i) u
  change ((v⁻¹ : Matˣ).val * Y i * v.val).det = (Y i).det
  exact Matrix.det_units_conj' v (Y i)

omit [Fintype ι] in
private theorem norm_det_segmentShift_conjugate (u : Aˣ) (θ : Angles)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hθ : ∀ i k, 1 / 2 ≤ (circlePoint (θ (i, k))).re) (i : ι) :
    (1 / 2 : ℝ) ^ n ≤
      ‖((segmentShift (unitaryMatrixConjugation u (angleMatrices ι n θ)) t) i).det‖ := by
  let e := unitaryMatrixConjugation u
  let z : B := fun i k => circlePoint (θ (i, k))
  rw [← show e (segmentShift (angleMatrices ι n θ) t) =
    segmentShift (e (angleMatrices ι n θ)) t from map_segmentShift e.toAlgHom _ _,
    det_unitaryMatrixConjugation]
  change (1 / 2 : ℝ) ^ n ≤ ‖((segmentShift (unitaryDiagonalAlgHom z) t) i).det‖
  rw [← map_segmentShift unitaryDiagonalAlgHom]
  change (1 / 2 : ℝ) ^ n ≤ ‖(Matrix.diagonal fun k => segmentShift (z i k) t).det‖
  rw [Matrix.det_diagonal, norm_prod]
  calc
    (1 / 2 : ℝ) ^ n = ∏ _k : Fin n, (1 / 2 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun k _ =>
      (half_le_segmentShift_re (hθ i k) ht).trans (Complex.re_le_norm _)

private theorem exists_smooth_cutoff_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = 1 ∧
      ∀ X, ‖X‖ ≤ R → b X = 1 := by
  let r := max R 0
  let b : ContDiffBump (0 : E) :=
    ⟨r + 1, r + 2, add_pos_of_nonneg_of_pos (le_max_right R 0) zero_lt_one, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), fun X hX => ?_⟩
  apply b.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  exact hX.trans ((le_max_left R 0).trans (by change r ≤ r + 1; linarith))

variable {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p

set_option maxHeartbeats 800000 in
/-- In the same angle coordinates, a single compactly supported smooth matrix
test gives the group test on every conjugate of all sufficiently small
diagonal torus points. -/
theorem exists_unitaryExponentialOrbitalTest {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : A → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ F 0 = f 1 ∧
      ∀ᶠ θ in 𝓝 (0 : Angles), ∀ g : G,
        F (unitaryMatrices ι n p g⁻¹ * torusAngleMap ι n θ * unitaryMatrices ι n p g) =
          f (g⁻¹ * torusPoint ι n p θ * g) := by
  obtain ⟨hfs, ψ, hψ, hfψ⟩ := hf
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let m := unitaryMatrices ι n p
  let coord : A →L[ℝ] (ι → Fin n → Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y i k l => Y i k l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdet : Continuous (Matrix.det : Mat → ℂ) := by
    rw [show (Matrix.det : Mat → ℂ) = _ from funext Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.smul
      (continuous_finsetProd _ fun i _ => continuous_id.matrix_elem (σ i) i)
  let D : Set A := ⋂ t : Icc (0 : ℝ) 1, ⋂ i : ι,
    {Y | (1 / 2 : ℝ) ^ n ≤ ‖((segmentShift Y t.val) i).det‖}
  have hD : IsClosed D := isClosed_iInter fun t => isClosed_iInter fun i => by
    refine isClosed_le continuous_const (hdet.comp ((continuous_apply i).comp ?_)).norm
    fun_prop
  let C := (m '' tsupport f) ∩ D
  have hC : IsCompact C := (hfs.image isClosedEmbedding_unitaryMatrices.continuous).inter_right hD
  have hU : C ×ˢ Icc (0 : ℝ) 1 ⊆ {z | IsUnit (segmentShift z.1 z.2)} := by
    intro z hz
    change IsUnit (segmentShift z.1 z.2)
    apply isUnit_pi_of_forall
    intro i
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    apply norm_pos_iff.mp
    have h := mem_iInter.mp (mem_iInter.mp hz.1.2 ⟨z.2, hz.2⟩) i
    exact (by positivity : 0 < (1 / 2 : ℝ) ^ n).trans_le h
  obtain ⟨R, hR⟩ := (hC.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_unitarySegmentResolvent.mono hU)
  obtain ⟨b, hb, hbK, hb₀, hb₁⟩ := exists_smooth_cutoff_norm_le (E := A) R
  let F (X : A) := b X • ψ (coord (NormedSpace.exp X))
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.mpr fun X => (NormedSpace.exp_analytic (𝕂 := ℝ) X).contDiffAt
  refine ⟨F, hb.smul ((hψ.comp coord.contDiff).comp hexp), hbK.smul_right,
    ?_, ?_⟩
  · simp only [F, hb₀, one_smul, NormedSpace.exp_zero]
    exact (hfψ 1).symm
  have hnear : ∀ᶠ θ : Angles in 𝓝 0,
      ∀ i k, |θ (i, k)| < π ∧ 1 / 2 ≤ (circlePoint (θ (i, k))).re := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    have h := (continuous_apply (i, k) : Continuous (fun θ : Angles => θ (i, k))).abs
    have h₁ : ∀ᶠ θ : Angles in 𝓝 0, |θ (i, k)| < π :=
      h.continuousAt.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
    have h' : Continuous (fun θ : Angles => (circlePoint (θ (i, k))).re) :=
      Complex.continuous_re.comp (contDiff_circlePoint.continuous.comp (continuous_apply (i, k)))
    have h₂ : ∀ᶠ θ : Angles in 𝓝 0, (1 / 2 : ℝ) < (circlePoint (θ (i, k))).re :=
      continuousAt_const.eventually_lt h'.continuousAt (by norm_num [circlePoint_zero])
    exact h₁.and (h₂.mono fun _ hθ => hθ.le)
  filter_upwards [hnear] with θ hθ
  intro g
  let e := unitaryMatrixConjugation g.val
  let y := g⁻¹ * torusPoint ι n p θ * g
  let X := e (torusAngleMap ι n θ)
  have hy : m y = e (angleMatrices ι n θ) := rfl
  have he : Continuous (e : A → A) := e.toLinearMap.continuous_of_finiteDimensional
  have heX : NormedSpace.exp X = m y := calc
    _ = e (NormedSpace.exp (torusAngleMap ι n θ)) := (NormedSpace.map_exp e he _).symm
    _ = _ := by rw [exp_torusAngleMap, hy]
  change b X • ψ (coord (NormedSpace.exp X)) = f y
  rw [heX, ← show f y = ψ (coord (m y)) from hfψ y]
  by_cases hz : f y = 0
  · rw [hz, smul_zero]
  · have hyD : m y ∈ D := by
      apply mem_iInter.mpr
      intro t
      apply mem_iInter.mpr
      intro i
      change (1 / 2 : ℝ) ^ n ≤ ‖((segmentShift (m y) t.val) i).det‖
      rw [hy]
      exact norm_det_segmentShift_conjugate g.val θ t.property (fun i k => (hθ i k).2) i
    have hyC : m y ∈ C := ⟨mem_image_of_mem _ (subset_tsupport _ hz), hyD⟩
    have hI : (∫ t in (0 : ℝ)..1, unitarySegmentResolvent (m y) t) = X := by
      rw [hy]
      exact integral_unitarySegmentResolvent_conjugate g.val θ hθ
    have hX : ‖X‖ ≤ R := by
      rw [← hI]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := R) (f := unitarySegmentResolvent (m y)) fun t ht =>
          hR (m y, t) ⟨hyC, by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht⟩
      simpa using h
    rw [hb₁ X hX, one_smul]

/-- Integrate a matrix test over conjugates of the imaginary diagonal. -/
def unitaryLieTorusOrbitGroupIntegral (μ : Measure G) (F : A → ℂ) (θ : Angles) : ℂ :=
  ∫ g : G, F (unitaryMatrices ι n p g⁻¹ * torusAngleMap ι n θ * unitaryMatrices ι n p g) ∂μ

/-- In exponential coordinates, the group orbital integral at nearby angles
is given on the group side by one compactly supported smooth Lie-algebra test. -/
theorem exists_unitaryExponentialOrbitalIntegralTest {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : A → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ F 0 = f 1 ∧
      ∀ᶠ θ in 𝓝 (0 : Angles), ∀ μ : Measure G,
        unitaryLieTorusOrbitGroupIntegral μ F θ = torusOrbitGroupIntegral μ f θ := by
  obtain ⟨F, hF, hK, hF₀, hnear⟩ := exists_unitaryExponentialOrbitalTest hf
  refine ⟨F, hF, hK, hF₀, ?_⟩
  filter_upwards [hnear] with θ hθ
  intro μ
  exact integral_congr_ae (Eventually.of_forall hθ)

end

end Langlands.RealReductive
