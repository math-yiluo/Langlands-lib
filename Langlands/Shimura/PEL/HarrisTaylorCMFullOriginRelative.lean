import Langlands.Shimura.PEL.HarrisTaylorCMFullOriginScalar

/-! # Relative cochains from origin evaluation -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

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
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "K∞" => D.archimedeanCentralizer C
local notation "P" => D.archimedeanPair C
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "p" => D.actualUnitaryPairProjection C (Nat.succ_pos r)
local notation "ι" => D.actualUnitaryPairInclusion C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Z" => ((1 : ℂ) ⊗ₜ[ℝ] D.positiveRealScalarLieGenerator)
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "Δ" => (⊥ : Subgroup (HarrisUnitaryGroup n I d))
local notation "Qs" => harrisUnitarySmoothQuotient n I d Δ
local notation "ρT" => cmHarrisFullTensorCompactAction D C U ρ
local notation "πT" => cmHarrisFullTensorLieAction D C U ρ
local notation "ρQ" => (harrisUnitarySmoothCompactAction n I d Δ).tprod
  ((cmHarrisUnitaryCoefficientRep D C ρ).comp (harrisUnitaryCompact n I d).subtype)
local notation "πQ" => lieTensorRepresentation (harrisUnitarySmoothLieAction Δ)
  (cmHarrisUnitaryCoefficientLie D C ρ)
local notation "Cq" => cmHarrisFullRelativeCochains D C U ρ
local notation "c" => cmHarrisFullOriginAlternating D C U ρ
local notation "T" => cmHarrisFullSliceTensor D C U ρ
local notation "B" => cmHarrisFullSliceAlternating D C U ρ

private local instance : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup S := Submodule.addCommGroup _

private local instance : AddCommGroup (S ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) («M» := S) (N := Wℂ)

private local instance : LieRing (Module.End ℂ (S ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S ⊗[ℂ] Wℂ))

private local instance : LieRing (Module.End ℂ (Qs ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := Qs ⊗[ℂ] Wℂ))

/-- Inserting the norm-one projection in the Lie arguments leaves origin evaluation unchanged. -/
theorem cmHarrisFullOriginAlternating_project {q : ℕ} (s : (Ω).X q)
    (x : Fin q → D.complexLieAlgebra) :
    c s (fun i => (ι).lieHom ((p).lieHom (x i))) = c s x := by
  simp only [cmHarrisFullOriginAlternating, LinearMap.compAlternatingMap_apply,
    AlternatingMap.compLinearMap_apply, LieHom.coe_toLinearMap,
    cmHarrisFullActualLieProjection_inclusion]

/-- The diagonal Lie action on an origin cochain value depends only on the norm-one
projection of its Lie argument. -/
theorem cmHarrisFullOriginAlternating_lie_project {q : ℕ} (s : (Ω).X q)
    (X : D.complexLieAlgebra) (x : Fin q → D.complexLieAlgebra) :
    πT X (c s x) = πT ((ι).lieHom ((p).lieHom X)) (c s x) := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub,
    D.sub_actualUnitaryLieProjection_eq_smul C (Nat.succ_pos r), map_smul,
    LinearMap.smul_apply, cmHarrisFullOriginAlternating_lieScalar, smul_zero]

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem stabilizer_factor (k : K∞) :
    ∃ a : positiveRealScalars, (ι).groupHom ((p).groupHom k) * z a = k := by
  let a : positiveRealScalars := ⟨harrisAbsMultiplierRoot n I d (κ k).val,
    Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
  refine ⟨a, (κ).injective ?_⟩
  rw [_root_.map_mul]
  apply Subtype.ext
  change ((κ ((ι).groupHom ((p).groupHom k))).val) *
    (C.realSimilitudesEquiv D.totallyRealBasis) (z a).val = (κ k).val
  rw [cmHarrisFullChartScalar]
  change (κ ((κ).symm ((harrisUnitaryPairInclusion n I d).groupHom
    ((harrisUnitaryPairProjection n I d (Nat.succ_pos r)).groupHom (κ k))))).val * _ = _
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Subtype.val (harrisKInfinity_compact_mul_scalar n I d (Nat.succ_pos r) (κ k))

/-- The stabilizer action on an origin cochain value depends only on its compact
norm-one projection. -/
theorem cmHarrisFullOriginAlternating_compact_project {q : ℕ} (s : (Ω).X q)
    (k : K∞) (x : Fin q → D.complexLieAlgebra) :
    ρT k (c s x) = ρT ((ι).groupHom ((p).groupHom k)) (c s x) := by
  obtain ⟨a, ha⟩ := stabilizer_factor D C k
  calc
    ρT k (c s x) = ρT ((ι).groupHom ((p).groupHom k) * z a) (c s x) := by rw [ha]
    _ = _ := by
      rw [_root_.map_mul, Module.End.mul_apply, cmHarrisFullOriginAlternating_stabilizerScalar]

private theorem slice_apply_project {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (x : Fin q → D.complexLieAlgebra) :
    B t g q (c s) (fun i => (p).lieHom (x i)) = (T t g).1 (c s x) := by
  rw [cmHarrisFullSliceAlternating_apply, cmHarrisFullOriginAlternating_project]

set_option maxRecDepth 1500 in
/-- The reconstructed alternating map satisfies the three relative conditions for the full
Harris stabilizer. -/
theorem cmHarrisFullOriginAlternating_mem {q : ℕ} (s : (Ω).X q) : c s ∈ Cq q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    apply cmHarrisFullSliceTensor_ext D C U ρ
    intro t g
    rw [← slice_apply_project D C U ρ s, map_zero]
    exact (cmHarrisFullOriginAlternating_slice_mem D C U ρ s t g).1.1 _
      i ((p).map_kAlgebra _ hi)
  · intro X hX x
    apply cmHarrisFullSliceTensor_ext D C U ρ
    intro t g
    have hL := (mem_coefficientIntertwiners.mp (T t g).2).2
    have hs := cmHarrisFullOriginAlternating_slice_mem D C U ρ s t g
    let b := B t g q (c s)
    let X₁ := (p).lieHom X
    let x₁ := fun i => (p).lieHom (x i)
    calc
      _ = (T t g).1 (πT ((ι).lieHom X₁) (c s x)) :=
        congrArg (T t g).1 (cmHarrisFullOriginAlternating_lie_project D C U ρ s X x)
      _ = πQ X₁ ((T t g).1 (c s x)) := hL X₁ _
      _ = πQ X₁ (b x₁) :=
        congrArg (πQ X₁) (slice_apply_project D C U ρ s t g x).symm
      _ = ∑ j, b (Function.update x₁ j ⁅X₁, x₁ j⁆) :=
        hs.1.2 X₁ ((p).map_kAlgebra X hX) x₁
      _ = ∑ j, (T t g).1 (c s (Function.update x j ⁅X, x j⁆)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have harg : Function.update x₁ j ⁅X₁, x₁ j⁆ =
            (fun i => (p).lieHom (Function.update x j ⁅X, x j⁆ i)) := by
          dsimp only [X₁, x₁]
          rw [← (p).lieHom.map_lie]
          exact (Function.comp_update (p).lieHom x j ⁅X, x j⁆).symm
        exact (congrArg (fun y => b y) harg).trans (slice_apply_project D C U ρ s t g _)
      _ = _ := (map_sum (T t g).1 _ _).symm
  · intro k x
    apply cmHarrisFullSliceTensor_ext D C U ρ
    intro t g
    have hK := (mem_coefficientIntertwiners.mp (T t g).2).1
    have hs := cmHarrisFullOriginAlternating_slice_mem D C U ρ s t g
    let b := B t g q (c s)
    let k₁ := (p).groupHom k
    let x₁ := fun i => (p).lieHom (x i)
    calc
      _ = b (fun j => (p).lieHom ((P).ad k (x j))) :=
        (slice_apply_project D C U ρ s t g _).symm
      _ = b (fun j => (Q).ad k₁ (x₁ j)) :=
        congrArg (fun y => b y) (funext fun j => (p).map_ad k (x j))
      _ = ρQ k₁ (b x₁) := hs.2 k₁ x₁
      _ = ρQ k₁ ((T t g).1 (c s x)) :=
        congrArg (ρQ k₁) (slice_apply_project D C U ρ s t g x)
      _ = (T t g).1 (ρT ((ι).groupHom k₁) (c s x)) := (hK k₁ _).symm
      _ = _ := congrArg (T t g).1
        (cmHarrisFullOriginAlternating_compact_project D C U ρ s k x).symm

/-- Origin evaluation assigns a relative cochain to a global form on the translated cover. -/
def cmHarrisFullOriginCochain {q : ℕ} (s : (Ω).X q) : Cq q :=
  ⟨c s, cmHarrisFullOriginAlternating_mem D C U ρ s⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
