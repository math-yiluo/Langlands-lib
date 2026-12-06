import Langlands.Shimura.PEL.HarrisTaylorCMFullDeRhamCover
import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamBetti
import Langlands.Shimura.Unitary.HarrisUnitaryBallFrame

/-! # Evaluation of global Harris CM de Rham forms in translated ball charts -/

noncomputable section

open NumberField _root_.Algebra TopologicalSpace
open scoped Classical ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution
open Langlands.Shimura.Coefficients
open Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex SmoothFormExactness
  LocalSectionDescent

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

open Langlands.Cohomology.CompactScalarExtensionMap

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G⁺" => harrisPositiveSubgroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "Ball" => harrisNegativeBallSet r
local notation "V" => (Fin r → ℂ)
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "Alt" q => (V [⋀^Fin q]→L[ℝ] Vc)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "o" => harrisBallOrigin r
local notation "T" => CMHarrisBallTransverse D C
local notation "BΓ" => CMHarrisFullCoverGroup D C U
local notation "p" => cmHarrisFullCoverProjection D C U
local notation "act" => cmHarrisFullCoverAction D C U
local notation "coeff" => cmHarrisFullCoverCoefficient D C U ρF
local notation "O" => (Opens.map p).obj ⊤
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U ρF)
local notation "frame" t => WithTopology.toTopology ⊥ (t : Gℝ)

local instance cmHarrisFullSectionFintypeEmb : Fintype I := Fintype.ofFinite I

/-- Evaluation of a global form at a point of the translated-ball cover. -/
def cmHarrisFullSectionAt {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (z : HarrisNegativeBall r) : Alt q :=
  s.1 ⟨(z, frame t, g), trivial⟩

local notation "η" => cmHarrisFullSectionAt D C U ρ

/-- The form in a fixed frame, extended by zero off the ball. -/
def cmHarrisFullSectionSlice {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) : V → Alt q :=
  slice O s.1 (frame t, g)

omit [IsCMField F] [IsScalarTower E F A] in
theorem cmHarrisFullSectionSlice_apply {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (z : HarrisNegativeBall r) :
    cmHarrisFullSectionSlice D C U ρ s t g z.val = η s t g z :=
  slice_of_mem _ _ z.2 (show _ ∈ O from trivial)

omit [IsCMField F] [IsScalarTower E F A] in
theorem contDiffOn_cmHarrisFullSectionSlice {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) :
    ContDiffOn ℝ ∞ (cmHarrisFullSectionSlice D C U ρ s t g) Ball := by
  intro z hz
  exact (SmoothFormDescent.IsSmooth.contDiffAt
    (show SmoothFormDescent.IsSmooth O s.1 from s.2.1)
    ⟨(⟨z, hz⟩, frame t, g), trivial⟩).contDiffWithinAt

omit [IsCMField F] [IsScalarTower E F A] in
/-- Rational and level translations of a form in a fixed ball chart. -/
theorem cmHarrisFullSectionAt_translations {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf)
    (z : HarrisNegativeBall r) (γ : Γ) (k : Kf) (v : Fin q → V) :
    η s (C.rationalMap γ * t) (ιf γ * g * k.val⁻¹) z v = ρF γ (η s t g z v) := by
  let l : BΓ := ((γ, k), 1)
  let x : O := ⟨(z, frame t, g), trivial⟩
  let y : O := ⟨(z, frame (C.rationalMap γ * t), ιf γ * g * k.val⁻¹), trivial⟩
  have hxy : actRel act l x.1 y.1 :=
    (cmHarrisFullCover_actRel_iff D C U l x.1 y.1).mpr ⟨by
      change z = harrisPositiveUnitaryProjection (1 : G⁺) • z
      rw [_root_.map_one, one_smul], by
      change C.rationalMap γ * t = C.rationalMap γ * t * ((1 : Gℝ)⁻¹)
      simp, rfl⟩
  have hs := s.2.2 l x y hxy
  change s.1 y = transform (actInv act) (actCoeff coeff) q l y.1 (s.1 x) at hs
  have he : actInv act l =ᶠ[nhds z.val] id := by
    filter_upwards [(isOpen_harrisNegativeBallSet r).mem_nhds z.2] with z' hz'
    change harrisBallMap (harrisPositiveUnitaryProjection ((1 : G⁺)⁻¹)) z' = z'
    rw [inv_one]
    exact (isSmoothAction_cmHarrisFullCoverAction D C U).one z' hz'
  change s.1 y v = ρF γ (s.1 x v)
  rw [hs, transform_apply, show y.1.1.val = z.val from rfl, he.fderiv_eq, fderiv_id]
  rfl

omit [IsCMField F] [IsScalarTower E F A] in
/-- A form in the translated frame, at the origin, is evaluated in the original frame
at the corresponding point on the norm-one orbit. -/
theorem cmHarrisFullSectionAt_frame {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) (b : G⁺)
    (Y : Fin q → M) :
    η s (t * b.val) g o (fun i => harrisBallFrame (1 : G¹) (Y i)) =
      η s t g (harrisPositiveUnitaryProjection b • o)
        (fun i => harrisBallFrame (harrisPositiveUnitaryProjection b) (Y i)) := by
  let h := harrisPositiveUnitaryProjection b
  let l : BΓ := ((1, 1), b⁻¹)
  let x : O := ⟨(h • o, frame t, g), trivial⟩
  let y : O := ⟨(o, frame (t * b.val), g), trivial⟩
  have hxy : actRel act l x.1 y.1 :=
    (cmHarrisFullCover_actRel_iff D C U l x.1 y.1).mpr ⟨by
      change o = harrisPositiveUnitaryProjection b⁻¹ • (h • o)
      rw [map_inv, inv_smul_smul], by
      change t * b.val = C.rationalMap 1 * t * (b.val⁻¹)⁻¹
      simp, by
      change g = ιf 1 * g * ((1 : Gf)⁻¹)
      simp⟩
  have hs := s.2.2 l x y hxy
  change s.1 y = transform (actInv act) (actCoeff coeff) q l y.1 (s.1 x) at hs
  change s.1 y _ = s.1 x _
  have hinv : actInv act l = harrisBallMap h := by
    change harrisBallMap (harrisPositiveUnitaryProjection (b⁻¹)⁻¹) = _
    rw [inv_inv]
  have hframe (i : Fin q) :
      fderiv ℝ (actInv act l) (o).val (harrisBallFrame (1 : G¹) (Y i)) =
        harrisBallFrame h (Y i) := by
    rw [hinv, ← one_smul G¹ o, ← harrisBallFrame_mul, mul_one]
  rw [hs, transform_apply, show y.1.1.val = (o).val from rfl]
  simp only [hframe]
  change ρF 1 _ = _
  rw [_root_.map_one]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
