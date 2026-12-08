import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSlice
import Langlands.Shimura.PEL.HarrisKottwitzSimilitudeField
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport
import Langlands.Shimura.Unitary.SimilitudeCentralizerTrace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The real trace density of a Harris centralizer -/

noncomputable section

open NumberField MeasureTheory Module Filter
open scoped Classical TensorProduct Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Algebra Langlands.CentralSimple Langlands.Shimura.KottwitzReal
open Langlands.Shimura.AlgebraInvolution

private theorem exp_topology_congr {D : Type*} [Ring D]
    {t t' : TopologicalSpace D} (h : t = t')
    [@IsTopologicalRing D t _] [@IsTopologicalRing D t' _] (x : D) :
    @NormedSpace.exp D _ t _ x = @NormedSpace.exp D _ t' _ x := by
  subst t'
  rfl

private theorem map_moduleExp {D M : Type*} [Ring D] [Algebra ℝ D] [Module.Finite ℝ D]
    [NormedRing M] [NormedAlgebra ℝ M] (j : D →ₐ[ℝ] M) (hj : Function.Injective j) (x : D) :
    letI : TopologicalSpace D := moduleTopology ℝ D
    letI : IsTopologicalRing D := IsModuleTopology.isTopologicalRing ℝ D
    j (NormedSpace.exp x) = NormedSpace.exp (j x) := by
  let ht : @IsTopologicalRing D (moduleTopology ℝ D) _ := by
    let : TopologicalSpace D := moduleTopology ℝ D
    exact IsModuleTopology.isTopologicalRing ℝ D
  let : NormedRing D := NormedRing.induced D M j hj
  let : NormedAlgebra ℝ D := NormedAlgebra.induced ℝ D M j
  let : IsModuleTopology ℝ D := isModuleTopologyOfFiniteDimensional
  have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) j
    j.toLinearMap.continuous_of_finiteDimensional x
    ((NormedSpace.expSeries_radius_eq_top ℝ D).symm ▸ edist_lt_top _ _)
  have he : NormedSpace.exp x =
      @NormedSpace.exp D _ (moduleTopology ℝ D) ht x :=
    @exp_topology_congr D _ _ _ (eq_moduleTopology ℝ D) inferInstance ht x
  exact (congrArg j he).symm.trans h

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "Mat" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

local notation "B" γ:max => (s).similitudeCentralizerAlgebra γ
local notation "τ" γ:max => (s).similitudeCentralizerInvolution γ
local notation "Bℝ" γ:max => ℝ ⊗[ℚ] (B γ)
local notation "G₁" => normOne s
local notation "y" γ:max => (s).diagonalPoints ℝ γ

/-- The placewise real matrix embedding of the rational centralizer algebra. -/
def realCentralizerMatrices (γ : (s).similitudes) : Bℝ γ →ₐ[ℝ] Mat :=
  (D.realMatrixEquiv C).toAlgHom.comp ((s).similitudeCentralizerInclusion γ ℝ)

local notation "j" γ:max => realCentralizerMatrices D C γ

private theorem realCentralizerMatrices_injective (γ : (s).similitudes) :
    Function.Injective (realCentralizerMatrices D C γ) :=
  (D.realMatrixEquiv C).injective.comp ((s).similitudeCentralizerInclusion_injective γ ℝ)

private theorem realCentralizerMatrices_involution (γ : (s).similitudes) (x : Bℝ γ) :
    (j γ) ((τ γ).baseChange ℝ x) =
      harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished ((j γ) x) := by
  change D.realMatrixEquiv C ((s).similitudeCentralizerInclusion γ ℝ ((τ γ).baseChange ℝ x)) = _
  rw [similitudeCentralizerInclusion_involution, D.realMatrixEquiv_involution]
  rfl

local notation "L" γ:max => (τ γ).realSkew
local notation "jL" γ:max => (j γ).toLinearMap.comp (L γ).subtype
local notation "V" γ:max => LinearMap.range (jL γ)

private theorem mem_realCentralizerSkew_iff (γ : (s).similitudes) (z : Mat) :
    z ∈ V γ ↔ harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished z = -z ∧
      Commute z (pointMatrices D C (y γ)) := by
  let a := (D.realMatrixEquiv C).symm z
  let g : A := (s).underlyingUnit γ
  let e := baseChangeElementCentralizer (F := ℚ) ℝ g
  have hy : pointMatrices D C (y γ) = D.realMatrixEquiv C ((1 : ℝ) ⊗ₜ[ℚ] g) := rfl
  constructor
  · rintro ⟨x, rfl⟩
    change (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished ((j γ) (x : Bℝ γ)) =
      -(j γ) (x : Bℝ γ)) ∧ Commute ((j γ) (x : Bℝ γ)) (pointMatrices D C (y γ))
    refine ⟨?_, ?_⟩
    · rw [← realCentralizerMatrices_involution,
        show (τ γ).baseChange ℝ (x : Bℝ γ) = -(x : Bℝ γ)
        from x.property, _root_.map_neg]
    · have h := (Subalgebra.mem_centralizer_iff ℝ).mp (e (x : Bℝ γ)).property
        ((1 : ℝ) ⊗ₜ[ℚ] g) (Set.mem_singleton _)
      rw [hy]
      exact (show Commute ((1 : ℝ) ⊗ₜ[ℚ] g) (e (x : Bℝ γ)).val from h).symm.map
        (D.realMatrixEquiv C)
  · rintro ⟨hskew, hcomm⟩
    rw [hy] at hcomm
    have ha : Commute ((1 : ℝ) ⊗ₜ[ℚ] g) a :=
      (D.realMatrixEquiv C).injective (by simpa only [_root_.map_mul, AlgEquiv.apply_symm_apply, a]
        using hcomm.symm.eq)
    let a' : Subalgebra.centralizer ℝ {((1 : ℝ) ⊗ₜ[ℚ] g)} :=
      ⟨a, (Subalgebra.mem_centralizer_iff ℝ).mpr fun w hw => by
        rw [Set.mem_singleton_iff.mp hw]; exact ha.eq⟩
    let b := e.symm a'
    have hb : (j γ) b = z := by
      change D.realMatrixEquiv C (e (e.symm a')).val = z
      rw [e.apply_symm_apply]
      exact (D.realMatrixEquiv C).apply_symm_apply z
    refine ⟨⟨b, ?_⟩, hb⟩
    change (τ γ).baseChange ℝ b = -b
    apply realCentralizerMatrices_injective D C γ
    rw [realCentralizerMatrices_involution, _root_.map_neg, hb]
    exact hskew

private theorem regularTrace_realMatrix (x : ℝ ⊗[ℚ] A) :
    regularTrace ℝ (ℝ ⊗[ℚ] A) x =
      (2 * (n : ℝ)) * ∑ v : E →+* ℝ, (Matrix.trace (D.realMatrixEquiv C x v)).re := by
  classical
  rw [regularTrace_apply, ← trace_mulLeft_algEquiv (D.realMatrixEquiv C), trace_mulLeft_pi,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => trace_mulLeft_matrix n _

variable [Module.Finite ℚ A] {c : ℝ}

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The real orbital normalization, transported to the centralizer algebra,
has the intrinsic regular trace density at the indicated scalar. -/
theorem hasSliceTraceDensity_of_orbitalMeasures (γ : (s).similitudes)
    (hD : D.IsDivision) (μ : Measure (normOne D.rationalInvolution))
    (O : OrbitalMeasures D C μ (D.rationalInvolution.diagonalPoints ℝ γ) c) (r : ℕ)
    (hr : ∀ b : B γ, regularTrace ℚ A b.val = (r : ℚ) * regularTrace ℚ (B γ) b) :
    (τ γ).HasSliceTraceDensity (O.centralizer.map (centralizerSliceEquiv s γ).symm)
      (c * Real.sqrt (((r : ℝ) / (2 * (n : ℝ))) ^ Module.finrank ℝ (L γ))) := by
  classical
  let := D.divisionRingOfIsDivision hD
  let := (s).similitudeCentralizerDivisionRing γ
  let L' := V γ
  let e : L γ ≃ₗ[ℝ] L' := LinearEquiv.ofInjective (jL γ)
    ((realCentralizerMatrices_injective D C γ).comp Subtype.val_injective)
  have hO : HasTraceDensity O.centralizer (fun x => pointMatrices D C x.val.val) L' c := by
    convert O.normalizedDensity using 2
    exact Submodule.ext (fun z => mem_realCentralizerSkew_iff D C γ z)
  let f := (centralizerSliceEquiv s γ).toHomeomorph.toMeasurableEquiv
  let : TopologicalSpace (Bℝ γ) := moduleTopology ℝ (Bℝ γ)
  let : IsTopologicalRing (Bℝ γ) := IsModuleTopology.isTopologicalRing ℝ (Bℝ γ)
  intro b
  let b' := b.map e
  have h := hO.tendsto_basis b'
  let Tr : Matrix (Fin (Module.finrank ℝ (L γ))) (Fin (Module.finrank ℝ (L γ))) ℝ :=
    Matrix.of fun i k => regularTrace ℝ (Bℝ γ) ((b i : Bℝ γ) * (b k : Bℝ γ))
  have htrace (x : Bℝ γ) :
      (∑ v : E →+* ℝ, (Matrix.trace ((j γ) x v)).re) =
        ((r : ℝ) / (2 * (n : ℝ))) * regularTrace ℝ (Bℝ γ) x := by
    have h₁ := regularTrace_realMatrix D C ((s).similitudeCentralizerInclusion γ ℝ x)
    have h₂ := regularTrace_mul_baseChange (B γ).val r hr ℝ x
    change regularTrace ℝ (ℝ ⊗[ℚ] A) ((s).similitudeCentralizerInclusion γ ℝ x) = _ at h₂
    rw [h₂] at h₁
    have hn : (2 * (n : ℝ)) ≠ 0 := by
      have hn' := D.rank_gt_one
      positivity
    have hz : (2 * (n : ℝ)) * (∑ v : E →+* ℝ, (Matrix.trace ((j γ) x v)).re) =
        (r : ℝ) * regularTrace ℝ (Bℝ γ) x := h₁.symm
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    exact (mul_comm _ _).trans hz
  have hGram :
      (Matrix.of fun i k =>
        ∑ v : E →+* ℝ, (Matrix.trace ((b' i : Mat) v * (b' k : Mat) v)).re) =
        ((r : ℝ) / (2 * (n : ℝ))) • Tr := by
    apply Matrix.ext
    intro i k
    change (∑ v : E →+* ℝ, (Matrix.trace (((j γ) (b i : Bℝ γ) * (j γ) (b k : Bℝ γ)) v)).re) =
      ((r : ℝ) / (2 * (n : ℝ))) * regularTrace ℝ (Bℝ γ) ((b i : Bℝ γ) * (b k : Bℝ γ))
    rw [← _root_.map_mul, htrace]
  have hdet :
      c * Real.sqrt |(Matrix.of fun i k =>
        ∑ v : E →+* ℝ, (Matrix.trace ((b' i : Mat) v * (b' k : Mat) v)).re).det| =
        c * Real.sqrt (((r : ℝ) / (2 * (n : ℝ))) ^ Module.finrank ℝ (L γ)) *
          Real.sqrt |Tr.det| := by
    rw [hGram, Matrix.det_smul, abs_mul, Fintype.card_fin, abs_of_nonneg (by positivity),
      Real.sqrt_mul (by positivity), mul_assoc]
  have hpoint (x : (τ γ).realSlice) :
      pointMatrices D C (f x).val.val =
        (j γ) (((τ γ).baseChange ℝ).underlyingUnit x.val : Bℝ γ) := rfl
  have hbox (ε : ℝ) :
      ((O.centralizer.map f.symm)
        {x : (τ γ).realSlice | (((τ γ).baseChange ℝ).underlyingUnit x.val : Bℝ γ) ∈
          (fun X : L γ => @NormedSpace.exp (Bℝ γ) _ (moduleTopology ℝ (Bℝ γ))
            (IsModuleTopology.isTopologicalRing ℝ (Bℝ γ)) (X : Bℝ γ)) ''
            {X | ∀ i, |b.repr X i| < ε}}) =
      O.centralizer ((fun x => pointMatrices D C x.val.val) ⁻¹'
        ((fun X : L' => NormedSpace.exp (X : Mat)) ''
          {X | ∀ i, |b'.repr X i| < ε})) := by
    rw [MeasurableEquiv.map_apply]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    let x := f.symm z
    have hz : pointMatrices D C z.val.val =
        (j γ) (((τ γ).baseChange ℝ).underlyingUnit x.val : Bℝ γ) := by
      simpa only [x, f.apply_symm_apply] using hpoint x
    rw [hz]
    constructor
    · rintro ⟨X, hX, he⟩
      refine ⟨e X, ?_,
        (map_moduleExp (j γ) (realCentralizerMatrices_injective D C γ) (X : Bℝ γ)).symm.trans
          (congrArg (j γ) he)⟩
      simpa only [Set.mem_ofPred_eq, b', Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply] using hX
    · rintro ⟨X, hX, he⟩
      obtain ⟨Y, rfl⟩ := e.surjective X
      refine ⟨Y, ?_,
        realCentralizerMatrices_injective D C γ
          ((map_moduleExp (j γ) (realCentralizerMatrices_injective D C γ) (Y : Bℝ γ)).trans he)⟩
      simpa only [Set.mem_ofPred_eq, b', Basis.map_repr, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply] using hX
  change Tendsto (fun ε : ℝ => ((O.centralizer.map f.symm) _).toReal /
    (2 * ε) ^ Module.finrank ℝ (L γ)) (𝓝[>] 0) (𝓝 (_ * Real.sqrt |Tr.det|))
  change Tendsto (fun ε : ℝ =>
      (O.centralizer ((fun x => pointMatrices D C x.val.val) ⁻¹'
        ((fun X : L' => NormedSpace.exp (X : Mat)) ''
          {X | ∀ i, |b'.repr X i| < ε}))).toReal / (2 * ε) ^ Module.finrank ℝ (L γ))
    (𝓝[>] 0) (𝓝 (c * Real.sqrt |(Matrix.of fun i k =>
      ∑ v : E →+* ℝ, (Matrix.trace ((b' i : Mat) v * (b' k : Mat) v)).re).det|)) at h
  rw [hdet] at h
  simpa only [hbox] using h

end Langlands.Shimura.KottwitzGlobal
