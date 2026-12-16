import Langlands.Covering.KazhdanPatterson.KPArchScalarTransfer
import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Covering.KazhdanPatterson.KPArchDilation

/-! # Triangular integrals for the matching operators -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open JacquetLanglands TraceFormula KTheory NumberField HarmonicAnalysis.Distribution
open _root_.MeasureTheory
attribute [local instance] trivialCoefficientAction
open private inverseCharacter anti_of_kernel from Langlands.Covering.KazhdanPatterson.KPArchMatchingTest

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : Global.ArchimedeanPlaceModel K 𝕜)
local notation "w" => (Sum.inr P.place : NumberFieldPlace K)
local notation "L" => GeneralLinear 2 (placeCompletion K w)

/-- Matrix coordinates in the field of the chosen infinite place model. -/
def modelIso : L ≃ₜ* GeneralLinear 2 𝕜 := by
  cases P with
  | ofIsReal hv => exact realLinearIso hv
  | ofIsComplex hv => exact complexLinearIso hv

theorem modelIso_apply (g : L) :
    modelIso P g = Matrix.GeneralLinearGroup.map P.ringEquiv.toRingHom g := by
  cases P <;> rfl

theorem continuous_triangle (a b : 𝕜ˣ) : Continuous (triangle a b) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triangle_val] <;> fun_prop

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ 2 c) (he : Even n)
local notation "E" => (C.datum.localCocycle w).Extension

/-- A matching operator with a continuous lift of each powered triangular line
on which its integral agrees with the original triangular integral. -/
structure TriangleMatching where
  op : MatchingOperator P.place C he
  lift : 𝕜ˣ → 𝕜ˣ → 𝕜 → E
  proj : ∀ a b z, modelIso P (lift a b z).right = triangle (a ^ n) (b ^ n) z
  cont : letI := C.topology w; ∀ a b, Continuous (lift a b)
  integral : letI : MeasurableSpace 𝕜 := borel _
    ∀ (ν : Measure 𝕜) [ν.IsAddHaarMeasure] (f : L → ℂ), IsSphericalTest P.place f →
      ∀ a b, (∫ z, op.apply f (lift a b z) ∂ν) =
        ∫ z, f ((modelIso P).symm (triangle a b z)) ∂ν

/-- A triangular matching whose operator also has the scalar normalization. -/
abbrev TriangleMatching.WithCenter := {D : TriangleMatching P C he // MatchesCenter D.op}

variable {C he} in
/-- Positive central compatibility in matrix coordinates, with finite weight image
on the preimage of each ray. -/
def MatchesDilation (T : MatchingOperator P.place C he) : Prop :=
  DilationLaw n (fun y : E => modelIso P y.right)
    (fun y => modelIso P (T.point y.right)) T.weight

theorem nonempty_triangleMatchingWithDilation :
    Nonempty {D : TriangleMatching P C he // MatchesCenter D.op ∧ MatchesDilation P D.op} := by
  cases P with
  | @ofIsReal v hv =>
    have hn : n = 2 := (eq_one_or_eq_two_of_isReal hζ hv).resolve_left (by
      rintro rfl; exact (by decide : ¬ Even 1) he)
    subst n
    let := C.topology (.inr v)
    let := C.group (.inr v)
    let p := realProjection C hv
    have hp := realProjection_covering C hv
    have hk := realProjection_ker C hv
    let χ := inverseCharacter C p hk
    have hχ (k : p.ker) : ‖χ k‖ = 1 := by
      let := Fintype.ofFinite (rootsOfUnity 2 K)
      exact Analysis.norm_finiteCharacter C.ε.val⁻¹ k.val.left
    obtain ⟨σ⟩ := PolarSection.nonempty hp
    let e := realLinearIso hv
    let d := radialRep (𝕜 := ℝ) (2 : ℝ)⁻¹
    have hd : IsProperMap d := by simpa using isProperMap_radialRep (𝕜 := ℝ) zero_lt_two
    let B := fun _ : GeneralLinear 2 ℝ => (1 : ℂ)
    have hval (f : GeneralLinear 2 (placeCompletion K (.inr v)) → ℂ)
        (y : (C.datum.localCocycle (.inr v)).Extension) :
        σ.transfer χ B y * f (e.symm (d (p y))) = σ.transfer χ (f ∘ e.symm) y := by
      simp only [PolarSection.transfer, halfTransfer, B, d, Complex.real_smul, Function.comp_apply]
      split <;> simp [p, mul_assoc]
    refine ⟨⟨⟨⟨e.symm ∘ d ∘ e, e.symm.toHomeomorph.isProperMap.comp (hd.comp e.toHomeomorph.isProperMap),
      σ.transfer χ B, σ.continuous_transfer χ hp hχ continuous_const,
      anti_of_kernel C p hk _ (σ.transfer_mul χ B), ?_⟩,
      fun a b z => σ.lift (triangle (a ^ 2) (b ^ 2) z), ?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro f hf x hx
      have h := real_regular_match C hv x (kpTrace_ne_zero_of_regular_even he x hx) hx χ
        (f ∘ e.symm) (hf.1.comp e.symm.continuous) (hf.2.2.1 hv) σ
      rw [show (fun y => (f ∘ e.symm) (realLinearIso hv y)) = f by
        funext y; exact congrArg f (e.symm_apply_apply y)] at h
      rw [← funext (hval f)] at h
      exact h
    · exact fun a b z => σ.proj _ (triangle_sq_mem_polarDomain a b z)
    · exact fun a b => σ.cont.comp_continuous (continuous_triangle _ _) (triangle_sq_mem_polarDomain a b)
    · intro ν _ f hf a b
      refine Eq.trans ?_ (σ.integral_triangle χ ν (f := f ∘ e.symm) (hf.2.2.1 hv) a b)
      apply integral_congr_ae
      filter_upwards with z
      exact hval f _
    · exact MatchesCenter.of_real hv _ χ σ hval
    · have hfin : (Set.range χ).Finite := by
        refine (Set.finite_range (fun a : rootsOfUnity 2 K => (C.ε.val⁻¹ a : ℂ))).subset ?_
        rintro _ ⟨k,rfl⟩
        exact ⟨k.val.left,rfl⟩
      change DilationLaw 2 p (fun y => e (e.symm (d (p y)))) _
      simp only [ContinuousMulEquiv.apply_symm_apply]
      exact σ.transfer_dilation χ hfin
  | @ofIsComplex v hv =>
    let := C.topology (.inr v)
    let := C.group (.inr v)
    let p := complexProjection C hv
    let j := complexLift C hv
    have hj := complexLift_proj C hv
    have hp := complexProjection_local C hv
    have hk := complexProjection_ker C hv
    let χ := inverseCharacter C p hk
    let e := complexLinearIso hv
    let d := radialRep (𝕜 := ℂ) (n : ℝ)⁻¹
    have hd : IsProperMap d := isProperMap_radialRep (NeZero.pos n)
    let B := fun _ : GeneralLinear 2 ℂ => (1 : ℂ)
    have hval (f : GeneralLinear 2 (placeCompletion K (.inr v)) → ℂ)
        (y : (C.datum.localCocycle (.inr v)).Extension) :
        complexTransfer p j hj χ n B y * f (e.symm (d (p y))) =
          complexTransfer p j hj χ n (f ∘ e.symm) y := by
      simp [complexTransfer, radialTransfer, B, d, Complex.real_smul, mul_assoc]
    refine ⟨⟨⟨⟨e.symm ∘ d ∘ e, e.symm.toHomeomorph.isProperMap.comp (hd.comp e.toHomeomorph.isProperMap),
      complexTransfer p j hj χ n B,
      continuous_complexTransfer p j hj χ n hp (complexProjection_finite C hv) (NeZero.pos n)
        (continuous_complexLift C hv) continuous_const,
      anti_of_kernel C p hk _ (complexTransfer_mul p j hj χ n B), ?_⟩,
      fun a b z => j (triangle (a ^ n) (b ^ n) z), ?_, ?_, ?_⟩, ?_, ?_⟩⟩
    · intro f hf x hx
      have h := complex_regular_match C hv x hx χ (f ∘ e.symm)
        (hf.1.comp e.symm.continuous) (hf.2.2.2 hv)
      rw [show (fun y => (f ∘ e.symm) (complexLinearIso hv y)) = f by
        funext y; exact congrArg f (e.symm_apply_apply y)] at h
      rw [← funext (hval f)] at h
      dsimp only [Global.ArchimedeanPlaceModel.place]
      rw [kpRankTwoTraceSigns_complex he x _ hv]
      exact h
    · exact fun _ _ _ => hj _
    · exact fun _ _ => (continuous_complexLift C hv).comp (continuous_triangle _ _)
    · intro ν _ f hf a b
      refine Eq.trans ?_ (integral_triangle_complexTransfer p j hj χ n (NeZero.pos n) ν
        (f := f ∘ e.symm) (hf.2.2.2 hv) a b)
      apply integral_congr_ae
      filter_upwards with z
      exact hval f _

    · exact MatchesCenter.of_complex hv _ χ hval
    · have hfin : (Set.range χ).Finite := by
        refine (Set.finite_range (fun a : rootsOfUnity n K => (C.ε.val⁻¹ a : ℂ))).subset ?_
        rintro _ ⟨k,rfl⟩
        exact ⟨k.val.left,rfl⟩
      change DilationLaw n p (fun y => e (e.symm (d (p y)))) _
      simp only [ContinuousMulEquiv.apply_symm_apply]
      exact complexTransfer_dilation p j hj χ hfin (NeZero.pos n)

theorem nonempty_triangleMatchingWithCenter : Nonempty (TriangleMatching.WithCenter P C he) :=
  (nonempty_triangleMatchingWithDilation P C he).map (fun D => ⟨D.val,D.property.1⟩)

theorem nonempty_triangleMatching : Nonempty (TriangleMatching P C he) :=
  (nonempty_triangleMatchingWithCenter P C he).map Subtype.val

end Langlands.KazhdanPatterson.KPArchRadial
