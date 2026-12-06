import Langlands.Analysis.SmoothFormResolution
import Langlands.Shimura.Unitary.HarrisNormalizedLevelHecke
import Langlands.Shimura.Unitary.HarrisUnitaryBallFrame

/-! # Transport of smooth forms on the normalized adelic level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory KottwitzReal Langlands.Analysis
  Langlands.Cohomology
open scoped Classical ContDiff

section Transition

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "σℝ" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ
local notation "Gᵘ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished

/-- The right classes of the unitary subgroup in the normalized real group. -/
abbrev NormalizedRealSign := G₁ ⧸ D.normalizedUnitaryOpen.toSubgroup

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem normalizedRealTransition_mem (a : G₁) (s : D.NormalizedRealSign) :
    (a • s).out⁻¹ * a * s.out ∈ D.normalizedUnitaryOpen.toSubgroup := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
  exact (MulAction.Quotient.coe_smul_out D.normalizedUnitaryOpen.toSubgroup a s).symm

/-- Compare the chosen real representative of `a • s` with `a` times the
chosen representative of `s`. The resulting factor belongs to the unitary group. -/
def normalizedRealTransition (a : G₁) (s : D.NormalizedRealSign) : Gᵘ :=
  (σℝ).unitaryEquivKernel.symm
    ⟨C.realSimilitudesHomeomorph ((a • s).out⁻¹ * a * s.out).val,
      D.normalizedRealTransition_mem a s⟩

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- In the real similitude group the transition is the ratio of the two representatives. -/
theorem normalizedRealTransition_inclusion (a : G₁) (s : D.NormalizedRealSign) :
    (σℝ).unitaryInclusion (D.normalizedRealTransition C a s) =
      (C.realSimilitudesHomeomorph (a • s).out.val)⁻¹ *
        C.realSimilitudesHomeomorph a.val * C.realSimilitudesHomeomorph s.out.val := by
  have h := congrArg Subtype.val ((σℝ).unitaryEquivKernel.apply_symm_apply
    ⟨C.realSimilitudesHomeomorph ((a • s).out⁻¹ * a * s.out).val,
      D.normalizedRealTransition_mem a s⟩)
  change (σℝ).unitaryInclusion (D.normalizedRealTransition C a s) =
    C.realSimilitudesHomeomorph ((a • s).out⁻¹ * a * s.out).val at h
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.map_mul, _root_.map_inv] using h

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
@[simp] theorem normalizedRealTransition_one (s : D.NormalizedRealSign) :
    D.normalizedRealTransition C 1 s = 1 := by
  apply (σℝ).unitaryInclusion_injective
  rw [D.normalizedRealTransition_inclusion]
  simp

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
theorem normalizedRealTransition_mul (a b : G₁) (s : D.NormalizedRealSign) :
    D.normalizedRealTransition C (a * b) s =
      D.normalizedRealTransition C a (b • s) * D.normalizedRealTransition C b s := by
  apply (σℝ).unitaryInclusion_injective
  simp only [D.normalizedRealTransition_inclusion, _root_.map_mul, mul_smul, Subgroup.coe_mul]
  group

/-- The transition and the rational element act together on the fiber at a level point. -/
def normalizedTransport {V : Type} [AddCommGroup V] [Module ℂ V] (U : CompactOpenLevel Gf)
    (ρ : Representation ℂ (Gᵘ × Gℚ) V) : OrbitLinearTransport ℂ Gℚ (D.NormalizedLevelSet U) V where
  map γ s := ρ (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1 s.1, γ)
  map_one s := by
    rw [_root_.map_one D.normalizedRationalDiagonal, Prod.fst_one, D.normalizedRealTransition_one]
    exact ρ.map_one
  map_mul γ δ s := by
    change ρ (D.normalizedRealTransition C (D.normalizedRationalDiagonal (γ * δ)).1 s.1, γ * δ) =
      ρ (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1
        ((D.normalizedRationalDiagonal δ).1 • s.1), γ) ∘ₗ
      ρ (D.normalizedRealTransition C (D.normalizedRationalDiagonal δ).1 s.1, δ)
    rw [_root_.map_mul D.normalizedRationalDiagonal, Prod.fst_mul, D.normalizedRealTransition_mul]
    let a : Gᵘ × Gℚ := (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1
      ((D.normalizedRationalDiagonal δ).1 • s.1), γ)
    let b : Gᵘ × Gℚ := (D.normalizedRealTransition C (D.normalizedRationalDiagonal δ).1 s.1, δ)
    change ρ (a * b) = ρ a * ρ b
    exact ρ.map_mul a b

/-- The finite double-coset sum acts on sections with this real transition. -/
def normalizedTransportHecke {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : CompactOpenLevel Gf) (ρ : Representation ℂ (Gᵘ × Gℚ) V) (g : Gf) :
    (D.normalizedTransport C U ρ).sections ⟶ (D.normalizedTransport C U ρ).sections :=
  D.normalizedLevelHeckeHom U g (D.normalizedTransport C U ρ) (fun _ _ _ _ => rfl)

end Transition

section Forms

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) (E →+* ℝ) C.distinguished
local notation "B" => harrisNegativeBallSet r

local instance normalizedBallMulAction : MulAction (Gᵘ × Gℚ) (HarrisNegativeBall r) :=
  MulAction.compHom (HarrisNegativeBall r) (MonoidHom.fst Gᵘ Gℚ)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem contDiffOn_normalizedBallMap (a : Gᵘ × Gℚ) :
    ContDiffOn ℝ ∞ (harrisBallMap a.1) B := contDiffOn_harrisBallMap a.1

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem normalizedBallMap_val (a : Gᵘ × Gℚ) (z : HarrisNegativeBall r) :
    harrisBallMap a.1 z.val = (a • z).val := harrisBallMap_val a.1 z

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

local notation "hB" => isOpen_harrisNegativeBallSet r

include C in
/-- Transport of ball forms by the real transition and the rational coefficient action. -/
def normalizedFormTransport (U : CompactOpenLevel Gf) (τ : Representation ℂ Gℚ W) (q : ℕ) :
    OrbitLinearTransport ℂ Gℚ (D.NormalizedLevelSet U)
      (smoothSections B ((Fin r → ℂ) [⋀^Fin q]→L[ℝ] W)) := by
  let τ₀ : Representation ℂ (Gᵘ × Gℚ) W := τ.comp (MonoidHom.snd Gᵘ Gℚ)
  exact D.normalizedTransport C U
    (formRep τ₀ hB (contDiffOn_normalizedBallMap D C) (normalizedBallMap_val D C) q)

include C in
/-- Transport on closed forms on the open ball with the same coefficient action. -/
def normalizedClosedFormTransport (U : CompactOpenLevel Gf) (τ : Representation ℂ Gℚ W) (q : ℕ) :
    OrbitLinearTransport ℂ Gℚ (D.NormalizedLevelSet U) (closedForms W hB q) := by
  let τ₀ : Representation ℂ (Gᵘ × Gℚ) W := τ.comp (MonoidHom.snd Gᵘ Gℚ)
  exact D.normalizedTransport C U
    (closedFormRep τ₀ hB (contDiffOn_normalizedBallMap D C) (normalizedBallMap_val D C) q)

end Forms

end Langlands.Shimura.CentralSimpleUnitaryData
