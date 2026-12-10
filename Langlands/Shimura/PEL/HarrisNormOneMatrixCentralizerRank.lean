import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification
import Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction
import Langlands.Shimura.Unitary.HarrisCartanTangentRank

/-! # The real matrix centralizer of a regular norm-one point -/

noncomputable section

open NumberField Algebra NormedSpace
open Langlands.LinearLieGroup
open scoped Classical Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mat)
local notation "𝔧" => normOneMatrixLie D C
local notation "ρ" => normOneMatrixRealization D C
local notation "e" => normOneMatrixEquiv D C
local notation "h𝔧" => normOneMatrixExp D C

/-- The subspace of the real norm-one Lie model fixed by the adjoint
action of the given norm-one point. -/
def normOneMatrixCentralizerLie (b : G₁) : Submodule ℝ 𝔧 :=
  (((h𝔧).adjoint (e b)).toLinearMap - LinearMap.id).ker

theorem mem_normOneMatrixCentralizerLie_iff (b : G₁) (X : 𝔧) :
    X ∈ normOneMatrixCentralizerLie D C b ↔ Commute (ρ b) (X : M) := by
  rw [normOneMatrixCentralizerLie, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  let g := (e b).val
  constructor
  · intro h
    have he := congrArg (fun Y : 𝔧 => (Y : M) * (g : M)) h
    change ((g : M) * (X : M) * ((g⁻¹ : Mˣ) : M)) * (g : M) = (X : M) * (g : M) at he
    rwa [mul_assoc ((g : M) * (X : M)), g.inv_mul, mul_one] at he
  · intro h
    apply Subtype.ext
    change (g : M) * (X : M) = (X : M) * (g : M) at h
    change (g : M) * (X : M) * ((g⁻¹ : Mˣ) : M) = X
    rw [h, mul_assoc, g.mul_inv, mul_one]

/-- The centralizer Lie model of a regular norm-one point has real dimension
equal to the matrix size times the number of real places. -/
def HarrisNormOneMatrixCentralizerRankStatement : Prop :=
  ∀ b : G₁, IsRegularSemisimple D C b.val →
    Module.finrank ℝ (normOneMatrixCentralizerLie D C b) = Fintype.card I * n

theorem harrisNormOneMatrixCentralizerRank :
    HarrisNormOneMatrixCentralizerRankStatement D C := by
  intro b hb
  let U (v : I) := MulEquiv.piUnits (normOneMatrixUnit D C b) v
  let T (v : I) := BaseChange.adjointDefect (U v)
  let Tℂ : Module.End ℂ M := LinearMap.pi fun v => (T v).comp (LinearMap.proj v)
  let Tℝ : Module.End ℝ 𝔧 := ((h𝔧).adjoint (e b)).toLinearMap - LinearMap.id
  let P := normOneMatrixRealForm D C
  have hT (X : 𝔧) : Tℂ (P.incl X) = P.incl (Tℝ X) := by
    funext v
    change T v ((X : M) v) = ((↑((h𝔧).adjoint (e b) X) : M) - (X : M)) v
    rw [BaseChange.adjointDefect_apply, IsExpLieAlgebra.adjoint_val]
    rfl
  let K (v : I) := (T v).ker
  let f : Tℂ.ker →ₗ[ℂ] ((v : I) → K v) :=
    { toFun := fun X v => ⟨X.val v,
        LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp X.property) v)⟩
      map_add' := fun _ _ => funext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => funext fun _ => Subtype.ext rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro X Y h
      apply Subtype.ext
      funext v
      exact congrArg (fun Z : (v : I) → K v => (Z v).val) h
    · intro Y
      let X : M := fun v => (Y v).val
      have hX : Tℂ X = 0 := funext fun v => LinearMap.mem_ker.mp (Y v).property
      exact ⟨⟨X, LinearMap.mem_ker.mpr hX⟩, rfl⟩
  have hU (v : I) : JacquetLanglands.IsRegularSemisimple (U v) :=
    (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic (U v).val).ne_zero
      (IsAlgClosed.splits _)).mp (hb v)
  change Module.finrank ℝ Tℝ.ker = Fintype.card I * n
  rw [P.finrank_ker_realForm Tℝ Tℂ hT, (LinearEquiv.ofBijective f hf).finrank_eq,
    Module.finrank_pi_fintype]
  simp only [K, T, BaseChange.finrank_ker_adjointDefect _ (hU _), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

/-- Full-dimensional injective Cartan parameters give a linear equivalence
onto the real centralizer Lie model. -/
theorem exists_harrisNormOneMatrixCartanLieEquiv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : G₁) (hb : IsRegularSemisimple D C b.val) (X : V →ₗ[ℝ] 𝔧)
    (hinj : Function.Injective X) (hdim : Module.finrank ℝ V = Fintype.card I * n)
    (hX : ∀ x, Commute (ρ b) (X x : M)) :
    ∃ B : V ≃ₗ[ℝ] normOneMatrixCentralizerLie D C b, ∀ x, (B x : 𝔧) = X x := by
  let Y : V →ₗ[ℝ] ↥(normOneMatrixCentralizerLie D C b) :=
    X.codRestrict (normOneMatrixCentralizerLie D C b) fun x =>
      (mem_normOneMatrixCentralizerLie_iff D C b (X x)).mpr (hX x)
  have hY : Function.Injective Y := fun _ _ h => hinj (congrArg Subtype.val h)
  have hdim' : Module.finrank ℝ V =
      Module.finrank ℝ ↥(normOneMatrixCentralizerLie D C b) :=
    hdim.trans (harrisNormOneMatrixCentralizerRank D C b hb).symm
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq (K := ℝ) (V := V)
    (V' := ↥(normOneMatrixCentralizerLie D C b)) Y hY hdim', fun _ => rfl⟩

end Langlands.Shimura.KottwitzReal
