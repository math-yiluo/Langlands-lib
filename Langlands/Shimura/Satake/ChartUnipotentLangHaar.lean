import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.TriangularAffineHaar
import Langlands.Shimura.Satake.ChartSkewHeight
import Langlands.Shimura.Satake.ChartUnipotentLangHaarStatement
import Langlands.Shimura.Satake.ChartUnipotentTriangular

/-! # Haar measure in unipotent Cayley coordinates -/

noncomputable section

open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure
open Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzUnramified.Satake

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ
local notation "Matrices" => MatrixProduct K p n

local instance langHaarValuativeRel : ValuativeRel F :=
  Langlands.Global.FiniteCompletion.valuativeRel p
local instance langHaarLocalField : IsNonarchimedeanLocalField F :=
  Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField p

variable (c : UnramifiedChart σ p n)

private theorem torus_coord_diagonal (t : c.torus) (w : FinitePlacesAbove K p) :
    (pointUnit c.charts t.1 : Matrices) w =
      Matrix.diagonal (Matrix.diag ((pointUnit c.charts t.1 : Matrices) w)) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.diag_apply]
  · rw [Matrix.diagonal_apply_ne _ hij, (c.mem_torus_iff t.1).1 t.2 w hij]

/-- Inverse torus conjugation acts on each matrix entry by its two
corresponding diagonal factors. -/
theorem chartAdInv_apply (t : c.torus) (X : Matrices)
    (w : FinitePlacesAbove K p) (i j : Fin n) :
    chartAdInv c t X w i j =
      (pointUnit c.charts (t⁻¹ : c.torus).1 : Matrices) w i i *
        X w i j * (pointUnit c.charts t.1 : Matrices) w j j := by
  have hl := torus_coord_diagonal c t⁻¹ w
  have hr := torus_coord_diagonal c t w
  calc
    _ = (Matrix.diagonal (Matrix.diag ((pointUnit c.charts (t⁻¹ : c.torus).1 : Matrices) w)) *
          X w * Matrix.diagonal (Matrix.diag ((pointUnit c.charts t.1 : Matrices) w))) i j := by
      change (((pointUnit c.charts (t⁻¹ : c.torus).1 : Matrices) w * X w) *
        (pointUnit c.charts t.1 : Matrices) w) i j = _
      rw [← hl, ← hr]
    _ = _ := by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; rfl

private theorem chartHeightProject_adInv (t : c.torus) (d : Fin n) (X : Matrices) :
    chartHeightProject d (chartAdInv c t X) = chartAdInv c t (chartHeightProject d X) := by
  funext w i j
  simp only [chartHeightProject_apply, chartAdInv_apply]
  split <;> simp

private theorem depends_on_lower_heights
    (S : ChartSkewUpper c ≃ₜ (∀ d : Fin n, chartSkewHeight c d))
    (hS : ∀ X d, (S X d : Matrices) = chartHeightProject d X.1)
    (hdepth : ∀ X Y d, (∀ k : Fin n, k < d → S X k = S Y k) →
      MatrixDepth (d.val + 1) (X.1 - Y.1))
    (f : ChartSkewUpper c → ChartSkewUpper c) (L : Matrices → Matrices)
    (hf : HasChartLinearPart c f L)
    (D : ∀ d : Fin n, chartSkewHeight c d → chartSkewHeight c d)
    (hD : ∀ d X Y,
      (D d (S X d) : Matrices) - (D d (S Y d) : Matrices) =
        chartHeightProject d (L (X.1 - Y.1)))
    (d : Fin n) (x y : ∀ d : Fin n, chartSkewHeight c d)
    (hxy : ∀ k : Fin n, k < d → x k = y k) :
    S (f (S.symm x)) d - D d (x d) = S (f (S.symm y)) d - D d (y d) := by
  let X := S.symm x
  let Y := S.symm y
  have hx : S X = x := S.apply_symm_apply x
  have hy : S Y = y := S.apply_symm_apply y
  have h := hf (d.val + 1) X Y (hdepth X Y d (by simpa only [hx, hy] using hxy))
  have hzero : chartHeightProject d ((f X).1 - (f Y).1 - L (X.1 - Y.1)) = 0 := by
    funext w i j
    simp only [chartHeightProject_apply]
    split
    · exact h w i j (by omega)
    · rfl
  rw [map_sub, map_sub, ← hS, ← hS, ← hD, hx, hy] at hzero
  apply Subtype.ext
  change (S (f X) d : Matrices) - (D d (x d) : Matrices) =
    (S (f Y) d : Matrices) - (D d (y d) : Matrices)
  apply sub_eq_zero.mp
  convert hzero using 1
  abel

/-- The product of additive Haar measures in height coordinates gives a
left Haar measure on the unipotent subgroup and the Lang scaling formula. -/
theorem chartUnipotentLangHaar : ChartUnipotentLangHaarStatement c := by
  intro _ _
  have := chartPoints_isTopologicalGroup c
  let B (d : Fin n) : Type _ := chartSkewHeight c d
  have : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  let : NontriviallyNormedField F := Valued.toNontriviallyNormedField F (WithZero (Multiplicative ℤ))
  have (w : FinitePlacesAbove K p) : Module.Finite F (w.1.adicCompletion K) :=
    FiniteExtension.local_finite p w.1
  have (d : Fin n) : IsModuleTopology F (B d) := isModuleTopologyOfFiniteDimensional
  have (d : Fin n) : LocallyCompactSpace (B d) := locallyCompactSpace_of_finiteDimensional F (B d)
  have (d : Fin n) : SecondCountableTopology (B d) :=
    secondCountableTopology_of_finiteDimensional F (B d)
  let (d : Fin n) : MeasurableSpace (B d) := borel (B d)
  have (d : Fin n) : BorelSpace (B d) := ⟨rfl⟩
  let μ₀ (d : Fin n) : Measure (B d) := addHaar
  have (d : Fin n) : (μ₀ d).IsAddHaarMeasure := inferInstanceAs (addHaar : Measure (B d)).IsAddHaarMeasure
  obtain ⟨C, hC⟩ := chartUnipotentCayleyStatement c
  obtain ⟨S, hS, hdepth⟩ := chartSkewHeightDecomposition c
  obtain ⟨hleft, hlang⟩ := chartUnipotentTriangular c C hC
  let e : (∀ d, B d) ≃ₜ chartUnipotent c := S.symm.trans C
  let μ := Measure.map e (Measure.pi μ₀)
  have : T2Space (chartUnipotent c) := e.symm.isEmbedding.t2Space
  refine ⟨μ, ?_, ?_⟩
  · refine { toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
             lt_top_of_isCompact := ?_
             map_mul_left_eq_self := ?_ }
    · intro s hs
      rw [Measure.map_apply e.continuous.measurable hs.isClosed.measurableSet]
      exact (e.isCompact_preimage.2 hs).measure_lt_top
    · intro a
      let f (x : ∀ d, B d) := e.symm (a * e x)
      have hmul : Continuous (fun u : chartUnipotent c => a * u) :=
        continuous_const.mul continuous_id
      have hf : Continuous f := e.symm.continuous.comp (hmul.comp e.continuous)
      let D (d : Fin n) : B d ≃ₜ+ B d := ContinuousAddEquiv.refl (B d)
      have hdep := depends_on_lower_heights c S hS (fun X Y d => (hdepth X Y d).1)
        (fun X => C.symm (a * C X)) id (hleft a) (fun _ x => x) (by
          intro d X Y
          rw [hS, hS, id_eq, map_sub])
      obtain ⟨g, hg, hmap⟩ := triangularAffineHaar (Fin n) B (fun d => d.val) D f hf
        hdep μ₀ (fun _ => 1) (by intro d; simp [D])
      have hmap' : Measure.map f (Measure.pi μ₀) = Measure.pi μ₀ := by
        simpa only [hg, Finset.prod_const_one, one_smul] using hmap
      have heq : (fun u : chartUnipotent c => a * u) ∘ e = e ∘ f := by
        funext x
        exact (e.apply_symm_apply (a * e x)).symm
      change Measure.map (fun u : chartUnipotent c => a * u) (Measure.map e (Measure.pi μ₀)) = μ
      rw [Measure.map_map hmul.measurable e.continuous.measurable, heq,
        ← Measure.map_map e.continuous.measurable hf.measurable, hmap']
  · intro t D hD
    obtain ⟨L, hL, hform, hlin⟩ := hlang t
    let f (x : ∀ d, B d) := e.symm (L (e x))
    have hf : Continuous f := e.symm.continuous.comp (hL.comp e.continuous)
    let D' (d : Fin n) : B d ≃ₜ+ B d := (D d).toContinuousLinearEquiv.toContinuousAddEquiv
    have hdep := depends_on_lower_heights c S hS (fun X Y d => (hdepth X Y d).1)
      (fun X => C.symm (L (C X))) (fun X => X - chartAdInv c t X) hlin (fun d => D d) (by
        intro d X Y
        rw [hD, hD, hS, hS, map_sub, map_sub, chartHeightProject_adInv]
        simp only [chartAdInv, mul_sub, sub_mul, map_sub]
        abel)
    obtain ⟨g, hg, hmap⟩ := triangularAffineHaar (Fin n) B (fun d => d.val) D' f hf
      hdep μ₀ (fun d => (distribHaarChar F (LinearEquiv.det (D d)))⁻¹)
      (fun d => map_linearEquiv_addHaar (μ₀ d) (D d))
    let L' := e.symm.trans (g.trans e)
    refine ⟨L', ?_, ?_⟩
    · intro u
      have hu : L' u = L u := by
        change e (g (e.symm u)) = L u
        rw [show g (e.symm u) = f (e.symm u) from congrFun hg _]
        simp only [f, e.apply_symm_apply]
      rw [hu, hform]
      simp only [← mul_assoc, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, one_mul]
    · have heq : (L' : chartUnipotent c → chartUnipotent c) ∘ e = e ∘ g := by
        funext x
        change e (g (e.symm (e x))) = e (g x)
        rw [e.symm_apply_apply]
      change Measure.map L' (Measure.map e (Measure.pi μ₀)) = _
      rw [Measure.map_map L'.continuous.measurable e.continuous.measurable, heq,
        ← Measure.map_map e.continuous.measurable g.continuous.measurable, hmap, Measure.map_smul,
        Finset.prod_inv_distrib]
      · rfl
      · exact e.continuous.measurable.aemeasurable

end Langlands.Shimura.KottwitzUnramified.Satake
