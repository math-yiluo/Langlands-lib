import Langlands.Shimura.PEL.HarrisTaylorCMFullOriginRelative

/-! # The fixed-level relative cochain and form equivalence -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 1500

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
  Langlands.Cohomology.CompactScalarExtensionMap Langlands.Shimura.KottwitzReal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K W : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup W] [Module K W]
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "n" => r + 1
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "o" => harrisBallOrigin r
local notation "P" => D.archimedeanPair C
local notation "p" => D.actualUnitaryPairProjection C (Nat.succ_pos r)
local notation "ι" => D.actualUnitaryPairInclusion C
local notation "î" => harrisUnitaryLieModelInclusion n I d
local notation "RF" => harrisUnitaryLieRealForm n I d
local notation "φ" => D.complexLieChartEquiv C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "Cq" => cmHarrisFullRelativeCochains D C U ρ
local notation "α" => cmHarrisFullCochainFormOnSlice D C U ρ
local notation "η" => cmHarrisFullSectionAt D C U ρ
local notation "β" => cmHarrisFullCochainSection D C U ρ
local notation "c₀" => cmHarrisFullOriginAlternating D C U ρ
local notation "c₁" => cmHarrisFullOriginCochain D C U ρ
local notation "Eval" => cmHarrisFullTwistedTensorEval D U C ρ

private local instance : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup S := Submodule.addCommGroup _

private local instance : AddCommGroup (S ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) («M» := S) (N := Wℂ)

private local instance : LieRing (Module.End ℂ (S ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S ⊗[ℂ] Wℂ))

private theorem origin_twisted_eval_frame {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (Y : Fin q → HarrisUnitaryLieModel n I d) :
    Eval t g (c₀ s fun i => (ι).lieHom (î (Y i))) =
      η s t g o (fun i => harrisBallFrame (1 : G¹) (Y i).val) := by
  rw [cmHarrisFullOriginAlternating_twistedEval]
  simp only [cmHarrisFullActualLieProjection_inclusion, harrisFrameCochain_apply_incl, one_smul,
    LinearEquiv.apply_symm_apply, cmHarrisFullSectionSlice_apply]

/-- Evaluating a form at the origin and rebuilding it in each chart recovers the section. -/
theorem cmHarrisFullCochainSection_origin {q : ℕ} (s : (Ω).X q) : β q (c₁ s) = s := by
  refine Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  obtain ⟨h, Y, hh, rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q x.1.1.val x.1.1.2 v
  let t := x.1.2.1.ofTopology
  let g := x.1.2.2
  let b := harrisPositiveSimilitudeEquiv n I d (1, h)
  have hb : b.val = j h := by
    simp only [b, harrisPositiveSimilitudeEquiv_apply, Subgroup.coe_one, _root_.map_one, one_mul]
  have hp : harrisPositiveUnitaryProjection b = h :=
    congrArg Prod.snd ((harrisPositiveSimilitudeEquiv n I d).symm_apply_apply
      ((1 : Units.posSubgroup ℝ), h))
  have hz : h • o = x.1.1 := Subtype.ext hh
  change α (c₁ s) t g x.1.1.val (fun i => harrisBallFrame h (Y i).val) =
    η s t g x.1.1 (fun i => harrisBallFrame h (Y i).val)
  rw [← hz, cmHarrisFullCochainFormOnSlice_frame]
  change Eval (t * j h) g (c₀ s fun i => (ι).lieHom (î (Y i))) = _
  rw [origin_twisted_eval_frame, ← hb, cmHarrisFullSectionAt_frame, hp]

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem scalar_mem_stabilizerLie : Z ∈ (P).kAlgebra := by
  change Z ∈ D.complexArchimedeanCentralizerLie C
  have hz : (φ) Z ∈ (D.complexArchimedeanCentralizerLie C).map (φ).toLieHom := by
    rw [D.complexLieChartEquiv_map_centralizer C, D.complexLieChartEquiv_positiveRealScalarLie C]
    change (1 : Matrix (Fin n) (Fin n) ℂ) * _ = _ * 1
    rw [one_mul, mul_one]
  obtain ⟨X, hX, he⟩ := hz
  exact (φ).injective he ▸ hX

omit [IsCMField F] [Module.Finite K W] in
private theorem cochain_project {q : ℕ} (c : Cq q) (x : Fin q → D.complexLieAlgebra) :
    c.1 x = c.1 (fun i => (ι).lieHom ((p).lieHom (x i))) := by
  let y := fun i => (ι).lieHom ((p).lieHom (x i))
  have h : ∀ i, x i - y i ∈ (P).kAlgebra := by
    intro i
    change x i - (ι).lieHom ((p).lieHom (x i)) ∈ (P).kAlgebra
    rw [D.sub_actualUnitaryLieProjection_eq_smul C (Nat.succ_pos r)]
    exact (P).kAlgebra.smul_mem _ (scalar_mem_stabilizerLie D C)
  have hr : ∀ s : Finset (Fin q), c.1 (s.piecewise x y) = c.1 y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.piecewise_insert, ← sub_add_cancel (x i) (y i), AlternatingMap.map_update_add]
      have hy : (s.piecewise x y) i = y i := Finset.piecewise_eq_of_notMem _ _ _ hi
      rw [c.2.1.1 _ i (by rw [Function.update_self]; exact h i),
        zero_add, ← hy, Function.update_eq_self, ih]
  simpa using hr Finset.univ

/-- Rebuilding the form and evaluating at the origin recovers the relative cochain. -/
theorem cmHarrisFullOriginCochain_section {q : ℕ} (c : Cq q) : c₁ (β q c) = c := by
  let s := β q c
  have he : (c₀ s).compLinearMap (ι).lieHom.toLinearMap =
      c.1.compLinearMap (ι).lieHom.toLinearMap := by
    refine (RF).alternating_ext (N' := S ⊗[ℂ] Wℂ) fun Y => ?_
    apply cmHarrisFullTwistedTensorEval_ext D C U ρ
    intro t g
    change Eval t g (c₀ s fun i => (ι).lieHom (î (Y i))) =
      Eval t g (c.1 fun i => (ι).lieHom (î (Y i)))
    rw [origin_twisted_eval_frame]
    change α c t g (o).val (fun i => harrisBallFrame (1 : G¹) (Y i).val) = _
    simpa only [one_smul, _root_.map_one, mul_one] using
      cmHarrisFullCochainFormOnSlice_frame D C U ρ c t g (1 : G¹) Y
  apply Subtype.ext
  apply AlternatingMap.ext
  intro x
  have hx := congrArg (fun a => a (fun i => (p).lieHom (x i))) he
  exact (cmHarrisFullOriginAlternating_project D C U ρ s x).symm.trans
    (hx.trans (cochain_project D C U ρ c x).symm)

/-- Relative cochains and global translated-cover forms are equivalent in each degree. -/
def cmHarrisFullCochainEquiv (q : ℕ) : Cq q ≃ₗ[ℂ] (Ω).X q :=
  LinearEquiv.ofBijective (β q)
    ⟨Function.LeftInverse.injective (cmHarrisFullOriginCochain_section D C U ρ),
      Function.RightInverse.surjective (cmHarrisFullCochainSection_origin D C U ρ)⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
