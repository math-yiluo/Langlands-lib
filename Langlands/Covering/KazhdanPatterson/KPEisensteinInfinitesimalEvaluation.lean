import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Global.AdelicGLSiegelShape
import Langlands.Global.ArchimedeanDifferentialGeometry
import Langlands.Group.GL.BlockUnipotentPattern

/-! # Infinitesimal Borel covariance of the inducing section at the identity -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u w

namespace Langlands.KazhdanPatterson

open Filter Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight (diagonalUnit)
open NumberField _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open ArchimedeanGL (EnvelopingAlgebra SmoothFunctions coordinateExtension unitsChart
  envelopingAction envelopingGenerator complexify realLieAlgebraToMatrix)
open scoped Classical Manifold ContDiff Topology Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]

local notation "V" => ArchimedeanMatrix K r
local notation "G∞" => ArchimedeanGL K r
local notation "coords" => archimedeanGLCoordinates K r

/-- The enveloping generator in a real direction of the mixed archimedean matrix space. -/
def archimedeanMatrixGenerator (X : V) : EnvelopingAlgebra K r :=
  envelopingGenerator K r (complexify K r ((realLieAlgebraToMatrix K r).symm X))

private def affineCurve (X : V) (t : ℝ) : InfiniteAdelicGL K r :=
  (coords).symm ((unitsChart K r).symm (1 + t • X))

private theorem affineCurve_zero (X : V) : affineCurve X 0 = 1 := by
  have h : (unitsChart K r).symm (1 : V) = (1 : G∞) := by
    change (unitsChart K r).symm (↑(1 : G∞) : V) = _
    exact IsOpenEmbedding.toOpenPartialHomeomorph_left_inv
      (Units.val : G∞ → V) Units.isOpenEmbedding_val
  rw [affineCurve, zero_smul, add_zero, h]
  exact map_one (coords).symm

private theorem affineCurve_tendsto (X : V) : Tendsto (affineCurve X) (𝓝 0) (𝓝 1) := by
  let e := unitsChart K r
  have h₁ : (1 : V) ∈ e.target := by
    rw [show e.target = Set.range (Units.val : G∞ → V) from
      IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
    exact ⟨1, rfl⟩
  have hlin : ContinuousAt (fun t : ℝ => (1 : V) + t • X) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hc : ContinuousAt (affineCurve X) 0 := by
    have he := (e.continuousAt_symm (by simpa only [zero_smul, add_zero] using h₁)).comp hlin
    exact (coords).symm.continuous.continuousAt.comp he
  simpa only [affineCurve_zero] using hc.tendsto

private theorem affineCurve_eventually_val (X : V) :
    (fun t : ℝ => (coords (affineCurve X t) : V)) =ᶠ[𝓝 0] fun t => 1 + t • X := by
  let e := unitsChart K r
  have ht : (1 : V) ∈ e.target := by
    rw [show e.target = Set.range (Units.val : G∞ → V) from
      IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
    exact ⟨1, rfl⟩
  have hc : Continuous (fun t : ℝ => (1 : V) + t • X) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, 1 + t • X ∈ e.target :=
    hc.continuousAt.preimage_mem_nhds (by simpa only [zero_smul, add_zero] using e.open_target.mem_nhds ht)
  filter_upwards [hmem] with t ht
  rw [affineCurve, ContinuousMulEquiv.apply_symm_apply]
  exact e.right_inv ht

private theorem affineCurve_hasDerivAt (X : V) :
    HasDerivAt (fun t : ℝ => (coords (affineCurve X t) : V)) X 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : V))
  exact (by simpa only [id_eq, one_smul] using h.congr_of_eventuallyEq (affineCurve_eventually_val X))

private theorem affineCurve_pow_hasDerivAt (X : V) (m : ℕ) :
    HasDerivAt (fun t : ℝ => (coords (affineCurve X t ^ m) : V)) ((m : ℝ) • X) 0 := by
  have hzero : (coords (affineCurve X 0) : V) = 1 := by rw [affineCurve_zero, map_one, Units.val_one]
  have hp (k : ℕ) : HasDerivAt (fun t : ℝ => (coords (affineCurve X t) : V) ^ k) ((k : ℝ) • X) 0 := by
    induction k with
    | zero => simp [hasDerivAt_const]
    | succ k ih =>
      simp only [pow_succ]
      change HasDerivAt ((fun t : ℝ => (coords (affineCurve X t) : V) ^ k) *
        (fun t : ℝ => (coords (affineCurve X t) : V))) (((k + 1 : ℕ) : ℝ) • X) 0
      simpa only [hzero, one_pow, mul_one, one_mul, Nat.cast_succ, add_smul, one_smul,
        add_comm] using ih.mul (affineCurve_hasDerivAt X)
  simpa only [map_pow, Units.val_pow_eq_pow_val] using hp m

private theorem hasDerivAt_lift_of_archimedean_curve {E : Type w} [Group E] [TopologicalSpace E]
    {p : E →* AdelicGL K r} (hp : IsOpenMap p) {φ : E → ℂ} (hf : IsArchimedeanSmooth p φ)
    {γ : ℝ → InfiniteAdelicGL K r} (hγ : γ 0 = 1) {X : V}
    (hX : HasDerivAt (fun t => (coords (γ t) : V)) X 0)
    {lift : ℝ → E} (hlift : Tendsto lift (𝓝 0) (𝓝 1))
    (hproj : ∀ᶠ t in 𝓝 0, p (lift t) = AdelicGL.ofInfinite K r (γ t)) :
    HasDerivAt (fun t => φ (lift t)) (envelopingDerivative p (archimedeanMatrixGenerator X) φ 1) 0 := by
  obtain ⟨h, hh⟩ := hf 1
  have ha : HasFDerivAt (coordinateExtension K r h) (fderiv ℝ (coordinateExtension K r h) 1) 1 :=
    ((ArchimedeanGL.coordinateExtension_contDiffAt K r h (1 : G∞)).differentiableAt (by simp)).hasFDerivAt
  have hc := ha.comp_hasDerivAt_of_eq 0 hX (by rw [hγ, map_one, Units.val_one])
  have heq : (fun t => φ (lift t)) =ᶠ[𝓝 0]
      fun t => coordinateExtension K r h (coords (γ t) : V) := by
    filter_upwards [hlift hh, hproj] with t ht ht'
    rw [ArchimedeanGL.coordinateExtension_apply, ContinuousMulEquiv.symm_apply_apply]
    simpa only [one_mul] using ht (γ t) ht'
  have hD : envelopingDerivative p (archimedeanMatrixGenerator X) φ 1 =
      fderiv ℝ (coordinateExtension K r h) 1 X := by
    rw [envelopingDerivative_eq_of_slice hp _ hh, archimedeanMatrixGenerator,
      ArchimedeanGL.envelopingAction_real_generator_apply]
    rw [show coords (1 : InfiniteAdelicGL K r) = 1 from map_one _]
    simp only [Units.val_one, LinearEquiv.apply_symm_apply, one_mul]
  rw [hD]
  exact hc.congr_of_eventuallyEq heq

private theorem affineCurve_ofInfinite_eventually_entry_eq (X : V) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin r, X i j = 0 →
      AdelicGL.ofInfinite K r (affineCurve X t) i j = (1 : AdelicGL K r) i j := by
  filter_upwards [affineCurve_eventually_val X] with t ht i j hij
  have hm : (coords (affineCurve X t)) i j = (1 : V) i j := by
    rw [ht, Matrix.add_apply, Matrix.smul_apply, hij, smul_zero, add_zero]
  have hi : affineCurve X t i j = (1 : InfiniteAdelicGL K r) i j := by
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    rw [← archimedeanGLCoordinates_apply, ← archimedeanGLCoordinates_apply, hm,
      show coords (1 : InfiniteAdelicGL K r) = 1 from map_one _]
    rfl
  apply Prod.ext
  · change affineCurve X t i j = ((1 : AdelicGL K r) i j).1
    rw [hi]
    by_cases he : i = j <;> simp only [Units.val_one, Matrix.one_apply, he, ite_true, ite_false] <;> rfl
  · change (1 : FiniteAdelicGL K r) i j = ((1 : AdelicGL K r) i j).2
    by_cases he : i = j <;> simp only [Units.val_one, Matrix.one_apply, he, ite_true, ite_false] <;> rfl

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {χ : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}

/-- The derivative of an inducing section in a strictly upper direction
vanishes at the identity. -/
theorem kpEisensteinSection_upperGenerator_eval_one
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ χ)
    {i j : Fin r} (hij : i < j) (x : mixedEmbedding.mixedSpace K) :
    letI := D.adelicTopology
    envelopingDerivative (kpNumberFieldAdelicProjection D)
      (archimedeanMatrixGenerator (Matrix.single i j x)) f 1 = 0 := by
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨_, hsm, _, _, huni⟩ :=
    (mem_borelInducedFunctions p U _ _ χ f).mp (Submodule.mem_inf.mp hf).1
  let a := i.val + 1
  let b := r - a
  have ha : a ≤ r := i.isLt
  have h : a + b = r := Nat.add_sub_of_le ha
  let X : V := Matrix.single i j x
  let g (t : ℝ) := AdelicGL.ofInfinite K r (affineCurve X t)
  let R (t : ℝ) := upperRightBlock h (g t).val
  let y (t : ℝ) := U.lift h (Multiplicative.ofAdd (R t))
  have hg₀ : g 0 = 1 := by
    change AdelicGL.ofInfinite K r (affineCurve X 0) = 1
    rw [affineCurve_zero]
    exact map_one (AdelicGL.ofInfinite K r)
  have hR₀ : R 0 = 0 := by
    change upperRightBlock h (g 0).val = 0
    rw [hg₀]
    ext k l
    have hne : blockCut h (Sum.inl k) ≠ blockCut h (Sum.inr l) :=
      fun hEq => Sum.inl_ne_inr ((blockCut h).injective hEq)
    change (↑(1 : AdelicGL K r) : Matrix (Fin r) (Fin r) (Adeles K))
      (blockCut h (Sum.inl k)) (blockCut h (Sum.inr l)) = 0
    rw [Units.val_one, Matrix.one_apply, ite_eq_right hne]
  have hy₀ : y 0 = 1 := by
    change U.lift h (Multiplicative.ofAdd (R 0)) = 1
    rw [hR₀]
    exact map_one (U.lift h)
  have hg : ContinuousAt g 0 := by
    have hg' := ((AdelicGL.ofInfinite K r).continuous.tendsto 1).comp (affineCurve_tendsto X)
    change Tendsto g (𝓝 0) (𝓝 ((AdelicGL.ofInfinite K r) 1)) at hg'
    rwa [map_one (AdelicGL.ofInfinite K r), ← hg₀] at hg'
  have hc : Continuous (fun z : AdelicGL K r =>
      U.lift h (Multiplicative.ofAdd (upperRightBlock h z.val))) := by
    have hR : Continuous (fun z : AdelicGL K r => upperRightBlock h z.val) := by
      apply continuous_matrix
      intro k l
      exact Units.continuous_val.matrix_elem _ _
    exact (U.continuous_lift h).comp (continuous_ofAdd.comp hR)
  have hyt : Tendsto y (𝓝 0) (𝓝 1) := by
    have ht := (hc.continuousAt.comp hg).tendsto
    change Tendsto y (𝓝 0) (𝓝 (y 0)) at ht
    rwa [hy₀] at ht
  have hproj : ∀ᶠ t in 𝓝 (0 : ℝ), p (y t) = g t := by
    filter_upwards [affineCurve_ofInfinite_eventually_entry_eq X] with t ht
    have hgEq : g t = blockUnipotent h (R t) := by
      apply eq_blockUnipotent_of_pattern
      intro k l hkl
      have hzero : X k l = 0 := by
        by_cases hk : k = i
        · by_cases hl : l = j
          · subst k
            subst l
            have hij' : i.val < j.val := hij
            dsimp [a] at hkl
            omega
          · simp [X, Matrix.single, Ne.symm hl]
        · simp [X, Matrix.single, Ne.symm hk]
      simpa only [g, Units.val_one, Matrix.one_apply] using ht k l hzero
    exact (U.isUnipotentLift h (R t)).trans hgEq.symm
  have hd := hasDerivAt_lift_of_archimedean_curve
    (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ) hsm
    (affineCurve_zero X) (affineCurve_hasDerivAt X) hyt hproj
  have hconst : (fun t => f (y t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => f 1 :=
    Eventually.of_forall fun t => by simpa only [y, mul_one] using huni h (Multiplicative.ofAdd (R t)) 1
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (f 1)).congr_of_eventuallyEq hconst)

private theorem exists_diagonal_units_of_offDiagonal_zero (g : AdelicGL K r)
    (hg : ∀ i j : Fin r, i ≠ j → g i j = 0) :
    ∃ d : Fin r → Ideles K, g = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) d := by
  have hUpper : g.val.IsUpperTriangular := by
    intro i j hlt
    exact hg i j (ne_of_gt hlt)
  let d := diagonalUnit g hUpper
  refine ⟨d, Units.ext ?_⟩
  ext i j
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h]
    exact hg _ _ h

/-- In every real diagonal direction, the differentiated evaluation at the
identity is a scalar multiple of evaluation at the identity on the space of
inducing sections. -/
theorem kpEisensteinSections_diagonalGenerator_eval_one (x : Fin r → mixedEmbedding.mixedSpace K) :
    letI := D.adelicTopology
    ∃ a : ℂ, ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ χ,
      envelopingDerivative (kpNumberFieldAdelicProjection D)
        (archimedeanMatrixGenerator (Matrix.diagonal x)) f 1 = a * f 1 := by
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let S := kpEisensteinSections D c σ hOpen hπ hA hσ χ
  let X : V := Matrix.diagonal x
  let X₀ := (n : ℝ)⁻¹ • X
  let γ (t : ℝ) := affineCurve X₀ t ^ n
  let g (t : ℝ) := AdelicGL.ofInfinite K r (γ t)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hγ₀ : γ 0 = 1 := by simp [γ, affineCurve_zero]
  have hγt : ContinuousAt γ 0 := by
    have h : ContinuousAt (affineCurve X₀) 0 := by
      rw [ContinuousAt, affineCurve_zero]
      exact affineCurve_tendsto X₀
    exact h.pow n
  have hg₀ : g 0 = 1 := by
    change AdelicGL.ofInfinite K r (γ 0) = 1
    rw [hγ₀]
    exact map_one (AdelicGL.ofInfinite K r)
  have hg : ContinuousAt g 0 := (AdelicGL.ofInfinite K r).continuous.continuousAt.comp hγt
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  obtain ⟨o, ho, hp'⟩ := hp (1 : D.cocycle.Extension)
  let y (t : ℝ) := o.symm (g t)
  have hpo : p (1 : D.cocycle.Extension) = o 1 := congrFun hp' 1
  have ht : g 0 ∈ o.target := by rw [hg₀, ← map_one p, hpo]; exact o.map_source ho
  have hy₀ : y 0 = 1 := by
    change o.symm (g 0) = 1
    rw [hg₀, ← map_one p, hpo]
    exact o.left_inv ho
  have hyt : Tendsto y (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt y 0 := (o.continuousAt_symm ht).comp hg
    simpa only [hy₀] using hc.tendsto
  have hproj : ∀ᶠ t in 𝓝 (0 : ℝ), p (y t) = g t := by
    filter_upwards [hg.preimage_mem_nhds (o.open_target.mem_nhds ht)] with t ht'
    exact (congrFun hp' _).trans (o.right_inv ht')
  have htorus : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ kpPowerCenterPreimage D c := by
    filter_upwards [affineCurve_ofInfinite_eventually_entry_eq X₀, hproj] with t ht' hpt
    obtain ⟨d, hd⟩ := exists_diagonal_units_of_offDiagonal_zero
      (AdelicGL.ofInfinite K r (affineCurve X₀ t)) (by
        intro i j hij
        have hz : X₀ i j = 0 := by simp [X₀, X, hij]
        simpa [Matrix.one_apply, hij] using ht' i j hz)
    change p (y t) ∈ kpPowerCenterImage K r n c
    refine ⟨d ^ n, pi_mem_scalarPiSubgroup (fun i => ⟨d i, rfl⟩), ?_⟩
    calc
      _ = (GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) d) ^ n := map_pow _ _ _
      _ = (AdelicGL.ofInfinite K r (affineCurve X₀ t)) ^ n := by rw [← hd]
      _ = g t := (map_pow (AdelicGL.ofInfinite K r) (affineCurve X₀ t) n).symm
      _ = _ := hpt.symm
  let evalDer (f : S) := envelopingDerivative p (archimedeanMatrixGenerator X) f.val 1
  have hd (f : S) : HasDerivAt (fun t => f.val (y t)) (evalDer f) 0 := by
    have hsm := ((mem_borelInducedFunctions p U _ _ χ f.val).mp
      (Submodule.mem_inf.mp f.property).1).2.1
    have hX : HasDerivAt (fun t => (coords (γ t) : V)) X 0 := by
      simpa only [γ, X₀, smul_smul, mul_inv_cancel₀ hn, one_smul] using affineCurve_pow_hasDerivAt X₀ n
    exact hasDerivAt_lift_of_archimedean_curve hp.isOpenMap hsm hγ₀ hX hyt hproj
  have hcov (f : S) (m : kpPowerCenterPreimage D c) :
      f.val m.val = (χ m : ℂ) * (borelHalfModulus p ⟨m, kpPowerCenterPreimage_le_borelPreimage D c m.2⟩ :
        ℂ) * f.val 1 := by
    have h := ((mem_borelInducedFunctions p U _ _ χ f.val).mp
      (Submodule.mem_inf.mp f.property).1).2.2.2.1 m 1
    simpa only [mul_one] using h
  suffices ∃ a : ℂ, ∀ f : S, evalDer f = a * f.val 1 by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, fun f hf => ha ⟨f, hf⟩⟩
  by_cases h : ∀ f : S, f.val 1 = 0
  · refine ⟨0, fun f => ?_⟩
    rw [zero_mul]
    have heq : (fun t => f.val (y t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) :=
      htorus.mono fun t ht' => by simpa only [h f, mul_zero] using hcov f ⟨y t, ht'⟩
    exact (hd f).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq heq)
  · push Not at h
    obtain ⟨f₀, hf₀⟩ := h
    refine ⟨evalDer f₀ / f₀.val 1, fun f => ?_⟩
    have heq : (fun t => f.val (y t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => (f.val 1 / f₀.val 1) * f₀.val (y t) := by
      filter_upwards [htorus] with t ht'
      rw [hcov f ⟨y t, ht'⟩, hcov f₀ ⟨y t, ht'⟩]
      field_simp
    rw [(hd f).unique (((hd f₀).const_mul (f.val 1 / f₀.val 1)).congr_of_eventuallyEq heq)]
    ring

/-- At the identity, the real strictly upper root directions annihilate
evaluation, and every real diagonal direction acts by a scalar on evaluation
in the inducing space. -/
def HasKPBorelInfinitesimalEvaluation : Prop :=
  letI := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let S := kpEisensteinSections D c σ hOpen hπ hA hσ χ
  (∀ f ∈ S, ∀ i j : Fin r, i < j → ∀ x : mixedEmbedding.mixedSpace K,
    envelopingDerivative p (archimedeanMatrixGenerator (Matrix.single i j x)) f 1 = 0) ∧
  ∀ x : Fin r → mixedEmbedding.mixedSpace K, ∃ a : ℂ, ∀ f ∈ S,
    envelopingDerivative p (archimedeanMatrixGenerator (Matrix.diagonal x)) f 1 = a * f 1

theorem kpEisensteinSections_hasBorelInfinitesimalEvaluation :
    HasKPBorelInfinitesimalEvaluation D σ c hOpen hπ hA hσ (χ := χ) :=
  ⟨fun _ hf _ _ hij x => kpEisensteinSection_upperGenerator_eval_one D σ c hOpen hπ hA hσ hf hij x,
    kpEisensteinSections_diagonalGenerator_eval_one D σ c hOpen hπ hA hσ⟩

end Langlands.KazhdanPatterson
