import Langlands.Endoscopy.Real.RealEllipticMomentDilation

/-! # The alternating special orbit has the Whittaker covector in its asymptotic cone -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticFiltration EllipticKilling EllipticTriple EllipticSpin EllipticSingular
  EllipticCorner EllipticFrame Filter

variable {m : ℕ} {s : PairSigns m} {k : Fin m → ℝ}

/-- The Killing functional of the toral representative transported by a spin frame. -/
def frameCovector (k : Fin m → ℝ) (g : Spin m) : Module.Dual ℂ (algebra m) :=
  killingForm ℂ (algebra m) (g • cartan fun i => (extend (scaled k) i : ℂ))

variable [NeZero m]

omit [NeZero m] in
theorem frameCovector_mem (k : Fin m → ℝ) (g : Spin m) (hc : Columns s (vector m g)) :
    frameCovector k g ∈ signedOrbit s k :=
  ⟨g,fun T => invariant realEllipticKilling (realization m) g _ T,hc⟩

private theorem frame_matrix (k : Fin m → ℝ) (g : Spin m) :
    matrix (g • cartan fun i => (extend (scaled k) i : ℂ)) =
      Complex.I • frequencyForm k (vector m g) := by
  let H := cartan fun i => (extend (scaled k) i : ℂ)
  have he : matrix (g • (-Complex.I • H)) = frequencyForm k (vector m g) := by
    rw [(realization m).equivariant, frequencyForm, pairedTranspose_vector]
    rw [(cartan_dual realEllipticKilling k).initial realEllipticKilling]
  rw [← he,scalar (realization m), show ∀ X : algebra m, matrix (-Complex.I • X) =
    -Complex.I • matrix X from fun X => map_smul LinearMap.toMatrix' _ X.val,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private def traceTest (T : algebra m) (M : Mat m) : ℂ :=
  Complex.I * ((2 * (m : ℂ)) * (M * matrix T).trace)

omit [NeZero m] in
private theorem traceTest_continuous (T : algebra m) : Continuous (traceTest T) := by
  unfold traceTest
  exact continuous_const.mul (continuous_const.mul (continuous_id.mul continuous_const).matrix_trace)

theorem frameCovector_limit {c : ℕ → ℝ} {g : ℕ → Spin m}
    (hl : Tendsto (fun n => (c n : ℂ) • frequencyForm k (vector m (g n))) atTop
      (𝓝 (matrix (nilpotent m)))) (T : algebra m) :
    Tendsto (fun n => (c n : ℂ) * frameCovector k (g n) T) atTop (𝓝 (whittakerCovector m T)) := by
  have he (n : ℕ) : (c n : ℂ) * frameCovector k (g n) T =
      traceTest T ((c n : ℂ) • frequencyForm k (vector m (g n))) := by
    rw [frameCovector, realEllipticKilling, frame_matrix, traceTest, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hw : whittakerCovector m T = traceTest T (matrix (nilpotent m)) := by
    change Complex.I * functional T = _
    rw [← dual_nilpotent realEllipticKilling,realEllipticKilling]
    rfl
  simp only [he,hw]
  exact ((traceTest_continuous T).tendsto _).comp hl

/-- A dilation of the special moment isometry gives an explicit limit in the signed orbit. -/
theorem alternating_cone (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    whittakerCovector m ∈ asymptoticCone (signedOrbit (alternating m) k) := by
  obtain ⟨Q,hc,hq,hd,hf⟩ := exists_special_moment ha hp
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hpos (n) : 0 < c n := by unfold c; positivity
  have hn (n) := (hpos n).ne'
  have hl : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg using fun n => covers m (stretch m (c n) * Q) (stretch_isometry (hn n) hq)
    (by rw [Matrix.det_mul,stretch_det m (hn n),hd,one_mul])
  refine ⟨c,fun n => frameCovector k (g n),hpos,hl,fun n => frameCovector_mem _ _ ?_,fun T _ => ?_⟩
  · rw [hg]; exact hc.stretch _
  apply frameCovector_limit
  simp only [hg]
  exact stretch_limit hf hn hl

variable {d : ℝˣ} {ρ : ℂ} {e : Chart d s}

theorem differential_cone_iff (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ) (E : ComplexChart e) :
    whittakerCovector m ∈ asymptoticCone (specialOrbit (differential ρ E k)) ↔ s = alternating m := by
  constructor
  · intro h
    obtain ⟨F,hf,hl⟩ := translate_inCone h
    exact (align_of_translate ha hp hr hreal hf hl).1
  · intro hs
    rw [specialOrbit_differential_eq hr hreal,hs]
    exact alternating_cone ha hp

theorem alternating_orbitFrame {w : Fin m → ℕ} (ha : StrictAnti w) (hp : ∀ i, 0 < w i)
    (hr : ρ ^ 2 = d.val) (hreal : star ρ = if Even m then -ρ else ρ)
    {j : Chart d (alternating m)} (J : ComplexChart j) :
    OrbitFrame d (alternating m) ρ w (differential ρ J (fun i => (w i : ℝ))) := by
  have ha' : StrictAnti (fun i => (w i : ℝ)) := fun _ _ h => Nat.cast_lt.mpr (ha h)
  exact (orbitFrame ha hp hr hreal ((differential_cone_iff ha' (fun i => Nat.cast_pos.mpr (hp i))
    hr hreal J).mpr rfl)).2

end Langlands.Endoscopy.Real.EllipticClifford
