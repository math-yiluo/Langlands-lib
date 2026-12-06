import Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup
import Langlands.Shimura.Unitary.SignatureDetOneLie
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The exponential Lie model of the determinant-one unitary group

The determinant-one group is a closed subgroup of complex matrix units. Its exponential Lie
submodule consists of the traceless skew-adjoint matrices. See `SignatureDetOneLieModel.md`.
-/

noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (r : ℕ)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "σ" => signatureAdjoint n r
local notation "𝔰" => signatureDetOneLie n r

private local instance : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℂ M
private local instance : NormedAlgebra ℝ M := NormedAlgebra.restrictScalars ℝ ℂ M

/-- The determinant-one signature group embedded in the ambient matrix units. -/
def signatureDetOneMatrixGroup (n r : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (signatureDetOne n r).map (signatureUnitary n r).subtype

local notation "G" => signatureDetOneMatrixGroup n r

theorem mem_signatureDetOneMatrixGroup_iff (g : Mˣ) :
    g ∈ G ↔ g.val * σ g.val = 1 ∧ g.val.det = 1 := by
  constructor
  · intro hg
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨((σ).mem_unitary_iff u.val).1 u.property, congrArg (fun z : Circle => (z : ℂ)) hu⟩
  · rintro ⟨hu, hd⟩
    exact Subgroup.mem_map.mpr ⟨⟨g, ((σ).mem_unitary_iff g).2 hu⟩, Circle.ext hd, rfl⟩

/-- The matrix realization preserves the group and its topology. -/
def signatureDetOneMatrixEquiv : signatureDetOne n r ≃ₜ* G where
  toFun g := ⟨g.val.val, Subgroup.mem_map.mpr ⟨g.val, g.property, rfl⟩⟩
  invFun u :=
    let h := (mem_signatureDetOneMatrixGroup_iff r u.val).1 u.property
    ⟨⟨u.val, ((σ).mem_unitary_iff u.val).2 h.1⟩, Circle.ext h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem isClosed_signatureDetOneMatrixGroup : IsClosed (G : Set Mˣ) := by
  have hσ : Continuous (σ : M → M) := (σ).linear.toContinuousLinearMap.continuous
  have hu : IsClosed {g : Mˣ | g.val * σ g.val = 1} :=
    isClosed_eq (Units.continuous_val.mul (hσ.comp Units.continuous_val)) continuous_const
  have hd : IsClosed {g : Mˣ | g.val.det = 1} :=
    isClosed_eq (Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det) continuous_const
  convert hu.inter hd using 1
  ext g
  exact mem_signatureDetOneMatrixGroup_iff r g

private theorem hasDerivAt_det_one_add_smul (X : M) :
    HasDerivAt (fun t : ℂ => (1 + t • X).det) X.trace 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C).det
  have heval (t : ℂ) : p.eval t = (1 + t • X).det := by
    change (Polynomial.evalRingHom t) (1 + Polynomial.X • X.map Polynomial.C).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval t ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) i j +
      Polynomial.X * Polynomial.C (X i j)) = (1 : M) i j + t * X i j
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hij : i = j <;>
      simp only [Matrix.one_apply, hij, ite_true, ite_false, Polynomial.eval_one,
        Polynomial.eval_zero]
  simpa only [heval, show p.derivative.eval 0 = X.trace from
    Matrix.derivative_det_one_add_X_smul X] using p.hasDerivAt (0 : ℂ)

private theorem hasFDerivAt_det_one :
    HasFDerivAt (Matrix.det : M → ℂ) (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap
      (1 : M) := by
  have hd : DifferentiableAt ℂ (Matrix.det : M → ℂ) 1 := by
    change DifferentiableAt ℂ (fun A : M => A.det) 1
    simp_rw [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro π _
    apply DifferentiableAt.const_mul
    exact (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ =>
      (Matrix.entryLinearMap ℂ ℂ (π i) i).toContinuousLinearMap.hasFDerivAt
        (x := (1 : M))).differentiableAt
  convert hd.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro X
  have hline : HasDerivAt (fun t : ℂ => (1 : M) + t • X) X 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const X).const_add (1 : M)
  exact (hasDerivAt_det_one_add_smul X).unique
    (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))

/-- The matrix derivative at the identity of a curve in the group is traceless and skew-adjoint. -/
theorem mem_signatureDetOneLie_of_hasDerivAt {γ : ℝ → G} {X : M}
    (h0 : (γ 0).val.val = 1) (hγ : HasDerivAt (fun t => (γ t).val.val) X 0) :
    X ∈ 𝔰 := by
  have h (t : ℝ) := (mem_signatureDetOneMatrixGroup_iff r (γ t).val).1 (γ t).property
  refine (mem_signatureDetOneLie_iff r X).2 ⟨?_, ?_⟩
  · have hσ : HasDerivAt (fun t => σ (γ t).val.val) (σ X) 0 :=
      (σ).linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ
    have hprod := hγ.mul hσ
    have heq : (fun t => (γ t).val.val) * (fun t => σ (γ t).val.val) = fun _ => (1 : M) :=
      funext fun t => (h t).1
    have hu : HasDerivAt (fun _ : ℝ => (1 : M)) (X + σ X) 0 := by
      rw [heq, h0, (σ).apply_one, mul_one, one_mul] at hprod
      exact hprod
    exact eq_neg_of_add_eq_zero_right (hu.unique (hasDerivAt_const (0 : ℝ) (1 : M)))
  · have hdet := (hasFDerivAt_det_one.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hγ h0.symm
    change HasDerivAt (fun t => (γ t).val.val.det) X.trace 0 at hdet
    rw [funext fun t => (h t).2] at hdet
    exact hdet.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))

/-- The matrix-unit exponential agrees with the determinant-one exponential curve. -/
theorem signatureDetOneMatrixEquiv_lieCurve (X : 𝔰) (t : ℝ) :
    (signatureDetOneMatrixEquiv r (signatureDetOneLieCurve r X t)).val =
      expUnit M (t • X.val) := by
  apply Units.ext
  exact signatureDetOneLieCurve_matrix r X t

theorem signatureDetOne_lieSubmodule :
    lieSubmodule G (isClosed_signatureDetOneMatrixGroup r) = (𝔰).toSubmodule := by
  ext X
  change X ∈ lieSubmodule G (isClosed_signatureDetOneMatrixGroup r) ↔ X ∈ 𝔰
  rw [mem_lieSubmodule (isClosed_signatureDetOneMatrixGroup r)]
  refine ⟨fun hX => ?_, fun hX t => ?_⟩
  · let γ (t : ℝ) : G := ⟨expUnit M (t • X), hX t⟩
    apply mem_signatureDetOneLie_of_hasDerivAt r (γ := γ)
    · change exp ((0 : ℝ) • X) = 1
      rw [zero_smul, exp_zero]
    · simpa only [γ, coe_expUnit, zero_smul, exp_zero, one_mul] using
        hasDerivAt_exp_smul_const X (0 : ℝ)
  · rw [← signatureDetOneMatrixEquiv_lieCurve r (⟨X, hX⟩ : 𝔰) t]
    exact (signatureDetOneMatrixEquiv r (signatureDetOneLieCurve r ⟨X, hX⟩ t)).property

/-- The traceless skew-adjoint matrices give the exponential charts for the signature group. -/
theorem isExpLieAlgebra_signatureDetOne :
    IsExpLieAlgebra G (𝔰).toSubmodule := by
  rw [← signatureDetOne_lieSubmodule r]
  exact isExpLieAlgebra_of_isClosed G (isClosed_signatureDetOneMatrixGroup r)

end Langlands.Shimura
