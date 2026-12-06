import Langlands.Shimura.Unitary.HarrisRankOneCompactWeight
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientCentre

/-! # The rank-one relative twist on the Harris real points -/

noncomputable section

open Algebra NumberField Matrix
open scoped Classical Matrix TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

section MatrixChart

variable {r : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "H" => HarrisRealGroup (r + 1) I d
local notation "P" => harrisIsotropicLineStabilizer (I := I) (d := d)
local notation "σₘ" => harrisArchimedeanInvolution (r + 1) I d

private theorem multiplier_eq_normSq_of_scalar {g : H} {a : ℂ}
    (ha : (harrisMatrixAt d g : M) = Matrix.scalar (Fin (r + 1)) a) :
    ((σₘ).multiplier g : ℝ) = Complex.normSq a := by
  have h := congrFun (((σₘ).mem_similitudes_iff g.val).mp g.property) d
  change (harrisMatrixAt d g : M) *
    signatureAdjoint (r + 1) (if d = d then r + 1 - 1 else r + 1) (harrisMatrixAt d g) =
    algebraMap ℝ M ((σₘ).multiplier g : ℝ) at h
  rw [ite_eq_left rfl, Nat.add_sub_cancel, ha, Matrix.scalar_apply,
    signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at h
  have he := congrFun₂ h (Fin.last r) (Fin.last r)
  exact Complex.ofReal_injective (by
    simpa only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
      Matrix.algebraMap_matrix_apply, ite_eq_left rfl, ite_true, Complex.coe_algebraMap] using
        he.symm)

theorem mem_harrisIsotropicLineStabilizer_of_scalar (hr : 0 < r) {g : H} {a : ℂ}
    (ha : (harrisMatrixAt d g : M) = Matrix.scalar (Fin (r + 1)) a) :
    g ∈ P hr := by
  have ha₀ : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact (harrisMatrixAt d g).isUnit.ne_zero ha
  rw [mem_harrisIsotropicLineStabilizer_iff]
  refine ⟨Units.mk0 a ha₀, ?_⟩
  rw [ha, Matrix.scalar_apply]
  funext i
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Units.val_mk0, smul_eq_mul]

theorem harrisIsotropicLineLogModulus_eq_zero_of_scalar (hr : 0 < r) (p : P hr) {a : ℂ}
    (ha : (harrisMatrixAt d (p : H) : M) = Matrix.scalar (Fin (r + 1)) a) :
    harrisIsotropicLineLogModulus hr p = 0 := by
  have hv := harrisIsotropicLineCharacter_smul hr p
  rw [ha, Matrix.scalar_apply] at hv
  have he : (harrisIsotropicLineCharacter hr p : ℂ) = a := by
    simpa only [Matrix.mulVec_diagonal, harrisIsotropicColumn_last, Pi.smul_apply, smul_eq_mul,
      mul_one] using (congrFun hv (Fin.last r)).symm
  rw [harrisIsotropicLineLogModulus, he, multiplier_eq_normSq_of_scalar ha,
    abs_of_nonneg (Complex.normSq_nonneg a), Complex.normSq_eq_norm_sq, Real.log_pow]
  ring

end MatrixChart

namespace KottwitzReal

open AlgebraInvolution

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Places" => E →+* ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "H" => HarrisRealGroup (r + 1) Places C.distinguished
local notation "Pₘ" => harrisIsotropicLineStabilizer (I := Places) (d := C.distinguished)
local notation "K₀" => harrisCompactFactor D C

private local instance : Fintype Places := Fintype.ofFinite Places
private local instance : TopologicalSpace B := moduleTopology ℝ B
private local instance : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup ℝ B

private def rankOneRealChart : G ≃* H :=
  C.realSimilitudesEquiv D.totallyRealBasis

local notation "e" => rankOneRealChart D C

private theorem continuous_rankOneRealChart : Continuous (e) := by
  have h : Continuous (D.realMatrixEquiv C) :=
    IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
  exact (((h.units_map _).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The pullback of the distinguished isotropic-line stabilizer to the Harris real points. -/
def harrisRealIsotropicLineStabilizer (hr : 0 < r) : Subgroup G :=
  (Pₘ hr).comap (e).toMonoidHom

local notation "P" => harrisRealIsotropicLineStabilizer D C

private def stabilizerChart (hr : 0 < r) : P hr →* Pₘ hr where
  toFun p := ⟨e (p : G), p.property⟩
  map_one' := Subtype.ext (map_one e)
  map_mul' p q := Subtype.ext (_root_.map_mul e (p : G) (q : G))

theorem isClosed_harrisRealIsotropicLineStabilizer (hr : 0 < r) :
    IsClosed (P hr : Set G) :=
  (isClosed_harrisIsotropicLineStabilizer (d := C.distinguished) hr).preimage
    (continuous_rankOneRealChart D C)

private theorem realChart_mem_harrisCompactPart_iff (g : G) :
    e g ∈ harrisCompactPart ↔ g ∈ K₀ := by
  change (C.realSimilitudesEquiv D.totallyRealBasis g ∈ harrisCompactPart) ↔
    (g ∈ D.archimedeanCentralizer C ∧ multiplier σ g = 1)
  rw [mem_harrisCompactPart_iff, D.realSimilitudesEquiv_mem_harrisKInfinity C,
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis]
  rfl

/-- The full real group has the line-stabilizer times compact factorization. -/
theorem exists_isotropicLineStabilizer_mul_harrisCompactFactor (hr : 0 < r) (g : G) :
    ∃ p k : G, p ∈ P hr ∧ k ∈ K₀ ∧ g = p * k := by
  obtain ⟨k, p, hk, hp, he⟩ := harrisRankOneCompactFactorization hr ((e g : H)⁻¹)
  refine ⟨(e).symm p⁻¹, (e).symm k⁻¹, ?_, ?_, ?_⟩
  · change e ((e).symm p⁻¹) ∈ Pₘ hr
    simpa only [MulEquiv.apply_symm_apply] using (Pₘ hr).inv_mem hp
  · rw [← realChart_mem_harrisCompactPart_iff, MulEquiv.apply_symm_apply]
    exact (harrisCompactPart (d := C.distinguished)).inv_mem hk
  · apply (e).injective
    rw [_root_.map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    simpa only [inv_inv, _root_.mul_inv_rev] using congrArg (fun x : H => x⁻¹) he

/-- The rank-one relative character on the actual line stabilizer. -/
def harrisRealRankOneTwist (hr : 0 < r) (s : ℂ) : P hr →* ℂˣ :=
  (harrisRankOneInductionTwist hr s).comp (stabilizerChart D C hr)

theorem continuous_harrisRealRankOneTwist (hr : 0 < r) (s : ℂ) :
    Continuous (harrisRealRankOneTwist D C hr s) :=
  (continuous_harrisRankOneInductionTwist hr s).comp
    (((continuous_rankOneRealChart D C).comp continuous_subtype_val).subtype_mk _)

theorem differentiable_harrisRealRankOneTwist (hr : 0 < r) (p : P hr) :
    Differentiable ℂ (fun s : ℂ => (harrisRealRankOneTwist D C hr s p : ℂ)) :=
  differentiable_harrisRankOneInductionTwist hr (stabilizerChart D C hr p)

theorem harrisRealRankOneTwist_eq_one_of_compact (hr : 0 < r) (s : ℂ) (p : P hr)
    (hp : (p : G) ∈ K₀) : harrisRealRankOneTwist D C hr s p = 1 :=
  harrisRankOneInductionTwist_eq_one_of_compact hr s (stabilizerChart D C hr p)
    ((realChart_mem_harrisCompactPart_iff D C (p : G)).mpr hp)

theorem norm_harrisRealRankOneTwist_imaginary (hr : 0 < r) (t : ℝ) (p : P hr) :
    ‖(harrisRealRankOneTwist D C hr (Complex.I * (t : ℂ)) p : ℂ)‖ = 1 :=
  norm_harrisRankOneInductionTwist_imaginary hr t (stabilizerChart D C hr p)

private theorem exists_scalar_of_central_point (z : Subgroup.center G) :
    ∃ a : ℂ, (harrisMatrixAt C.distinguished (e (z : G)) : M) = Matrix.scalar (Fin (r + 1)) a := by
  have hz : (harrisMatrixAt C.distinguished (e (z : G)) : M) ∈ Set.center M := by
    apply Semigroup.mem_center_iff.mpr
    intro x
    let b := D.realMatrixEquiv C
    let y := b.symm (fun _ => x)
    have he := congrFun (realElement_commute_of_mem_center D C z y |>.map b).eq C.distinguished
    simp only [Pi.mul_apply, y, AlgEquiv.apply_symm_apply] at he
    exact he.symm
  rw [Matrix.center_eq_range] at hz
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, ha.symm⟩

theorem center_le_harrisRealIsotropicLineStabilizer (hr : 0 < r) :
    Subgroup.center G ≤ P hr := by
  intro z hz
  obtain ⟨a, ha⟩ := exists_scalar_of_central_point D C ⟨z, hz⟩
  exact mem_harrisIsotropicLineStabilizer_of_scalar hr ha

theorem harrisRealRankOneTwist_eq_one_of_center (hr : 0 < r) (s : ℂ) (p : P hr)
    (hp : (p : G) ∈ Subgroup.center G) : harrisRealRankOneTwist D C hr s p = 1 := by
  obtain ⟨a, ha⟩ := exists_scalar_of_central_point D C ⟨(p : G), hp⟩
  have he := harrisIsotropicLineLogModulus_eq_zero_of_scalar hr (stabilizerChart D C hr p) ha
  apply Units.ext
  simp [harrisRealRankOneTwist, he]

/-- The extension of the relative logarithm to the Harris real points. -/
def harrisRealRankOneLogWeight (hr : 0 < r) (g : G) : ℝ :=
  harrisRankOneCompactLogWeight hr (e g)

theorem continuous_harrisRealRankOneLogWeight (hr : 0 < r) :
    Continuous (harrisRealRankOneLogWeight D C hr) :=
  (continuous_harrisRankOneCompactLogWeight hr).comp (continuous_rankOneRealChart D C)

@[simp] theorem harrisRealRankOneLogWeight_one (hr : 0 < r) :
    harrisRealRankOneLogWeight D C hr (1 : G) = 0 := by
  simp [harrisRealRankOneLogWeight]

theorem harrisRealRankOneLogWeight_mul_left (hr : 0 < r) (p : P hr) (g : G) :
    harrisRealRankOneLogWeight D C hr ((p : G) * g) =
      harrisRealRankOneLogWeight D C hr p + harrisRealRankOneLogWeight D C hr g := by
  rw [harrisRealRankOneLogWeight, _root_.map_mul]
  exact (harrisRankOneCompactLogWeight_mul_left hr (stabilizerChart D C hr p) (e g)).trans
    (congrArg (· + harrisRealRankOneLogWeight D C hr g)
      (harrisRankOneCompactLogWeight_on_stabilizer hr (stabilizerChart D C hr p)).symm)

theorem harrisRealRankOneLogWeight_mul_right (hr : 0 < r) (g k : G) (hk : k ∈ K₀) :
    harrisRealRankOneLogWeight D C hr (g * k) = harrisRealRankOneLogWeight D C hr g := by
  rw [harrisRealRankOneLogWeight, _root_.map_mul]
  exact harrisRankOneCompactLogWeight_mul_right hr (e g) (e k)
    ((realChart_mem_harrisCompactPart_iff D C k).mpr hk)

theorem harrisRealRankOneTwist_coe (hr : 0 < r) (s : ℂ) (p : P hr) :
    (harrisRealRankOneTwist D C hr s p : ℂ) =
      Complex.exp (s * (harrisRealRankOneLogWeight D C hr p : ℂ)) := by
  change (harrisRankOneInductionTwist hr s (stabilizerChart D C hr p) : ℂ) = _
  rw [harrisRankOneInductionTwist_coe]
  exact congrArg (fun t : ℝ => Complex.exp (s * (t : ℂ)))
    (harrisRankOneCompactLogWeight_on_stabilizer hr (stabilizerChart D C hr p)).symm

/-- The additive weight for right translation in the compact picture. -/
def harrisRealRankOneLogCocycle (hr : 0 < r) (x g : G) : ℝ :=
  harrisRealRankOneLogWeight D C hr (x * g) - harrisRealRankOneLogWeight D C hr x

theorem continuous_harrisRealRankOneLogCocycle (hr : 0 < r) :
    Continuous (fun x : G × G => harrisRealRankOneLogCocycle D C hr x.1 x.2) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact ((continuous_harrisRealRankOneLogWeight D C hr).comp (continuous_fst.mul continuous_snd)).sub
    ((continuous_harrisRealRankOneLogWeight D C hr).comp continuous_fst)

theorem harrisRealRankOneLogCocycle_mul (hr : 0 < r) (x g h : G) :
    harrisRealRankOneLogCocycle D C hr x (g * h) =
      harrisRealRankOneLogCocycle D C hr x g + harrisRealRankOneLogCocycle D C hr (x * g) h := by
  simp only [harrisRealRankOneLogCocycle, mul_assoc]
  ring

theorem harrisRealRankOneLogCocycle_mul_left (hr : 0 < r) (p : P hr) (x g : G) :
    harrisRealRankOneLogCocycle D C hr ((p : G) * x) g =
      harrisRealRankOneLogCocycle D C hr x g := by
  simp only [harrisRealRankOneLogCocycle, mul_assoc, harrisRealRankOneLogWeight_mul_left]
  ring

/-- Factorization, central normalization and relative weights on the Harris real points. -/
def HarrisRankOneRealTwistStatement (hr : 0 < r) : Prop :=
  IsClosed (P hr : Set G) ∧ Subgroup.center G ≤ P hr ∧
    (∀ g : G, ∃ p k : G, p ∈ P hr ∧ k ∈ K₀ ∧ g = p * k) ∧
    (∀ s : ℂ, Continuous (harrisRealRankOneTwist D C hr s)) ∧
    (∀ p : P hr, Differentiable ℂ (fun s : ℂ => (harrisRealRankOneTwist D C hr s p : ℂ))) ∧
    (∀ (s : ℂ) (p : P hr), (p : G) ∈ K₀ → harrisRealRankOneTwist D C hr s p = 1) ∧
    (∀ (s : ℂ) (p : P hr), (p : G) ∈ Subgroup.center G → harrisRealRankOneTwist D C hr s p = 1) ∧
    (∀ (t : ℝ) (p : P hr), ‖(harrisRealRankOneTwist D C hr (Complex.I * (t : ℂ)) p : ℂ)‖ = 1) ∧
    Continuous (harrisRealRankOneLogWeight D C hr) ∧
    (∀ (p : P hr) (g : G), harrisRealRankOneLogWeight D C hr ((p : G) * g) =
      harrisRealRankOneLogWeight D C hr p + harrisRealRankOneLogWeight D C hr g) ∧
    (∀ g k : G, k ∈ K₀ → harrisRealRankOneLogWeight D C hr (g * k) =
      harrisRealRankOneLogWeight D C hr g) ∧
    Continuous (fun x : G × G => harrisRealRankOneLogCocycle D C hr x.1 x.2) ∧
    (∀ x g h : G, harrisRealRankOneLogCocycle D C hr x (g * h) =
      harrisRealRankOneLogCocycle D C hr x g + harrisRealRankOneLogCocycle D C hr (x * g) h) ∧
    (∀ (p : P hr) (x g : G), harrisRealRankOneLogCocycle D C hr ((p : G) * x) g =
      harrisRealRankOneLogCocycle D C hr x g)

theorem harrisRankOneRealTwistProperties (hr : 0 < r) :
    HarrisRankOneRealTwistStatement D C hr :=
  ⟨isClosed_harrisRealIsotropicLineStabilizer D C hr,
    center_le_harrisRealIsotropicLineStabilizer D C hr,
    exists_isotropicLineStabilizer_mul_harrisCompactFactor D C hr,
    continuous_harrisRealRankOneTwist D C hr, differentiable_harrisRealRankOneTwist D C hr,
    harrisRealRankOneTwist_eq_one_of_compact D C hr, harrisRealRankOneTwist_eq_one_of_center D C hr,
    norm_harrisRealRankOneTwist_imaginary D C hr, continuous_harrisRealRankOneLogWeight D C hr,
    harrisRealRankOneLogWeight_mul_left D C hr, harrisRealRankOneLogWeight_mul_right D C hr,
    continuous_harrisRealRankOneLogCocycle D C hr, harrisRealRankOneLogCocycle_mul D C hr,
    harrisRealRankOneLogCocycle_mul_left D C hr⟩

end KottwitzReal

end Langlands.Shimura
