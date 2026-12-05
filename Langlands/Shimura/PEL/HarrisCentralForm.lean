import Langlands.Shimura.PEL.HarrisFormEven
import Langlands.Global.RealTensorSplitting

/-! # Central representatives of locally standard Harris forms -/

noncomputable section

open NumberField _root_.Algebra Langlands.CentralSimple
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.GroupScheme.SU3Root Global Landherr

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution
local notation "Af" => FiniteAdeles ℚ
local notation "Ef" => (E ⊗[ℚ] Af)
local notation "Ff" => (F ⊗[E] Ef)
local notation "CF" => (Af ⊗[ℚ] F)

private def realCenterEvaluation (χ : F →+* ℂ) : ℝ ⊗[ℚ] F →ₐ[ℝ] ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℝ ℂ) χ.toRatAlgHom
    (fun _ _ => Commute.all _ _)

private theorem realCenterEvaluation_conj (χ : F →+* ℂ) (z : ℝ ⊗[ℚ] F) :
    realCenterEvaluation χ (harrisRationalCenterConjugation (E := E) ℝ z) =
      star (realCenterEvaluation χ z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, star_add, hx, hy]
  | tmul r a =>
    change (r : ℂ) * χ (cmConjugation E F a) = star ((r : ℂ) * χ a)
    rw [embedding_cmConjugation, star_mul]
    simp [Complex.star_def, mul_comm]

/-- A real isometry makes the descended reduced norm totally positive. -/
theorem LocallyStandardRegularForm.fieldNorm_positive (s : LocallyStandardRegularForm σ)
    (a : Eˣ) (ha : harrisFieldNorm D (s.unit : A) = algebraMap E F (a : E)) :
    ∀ v : E →+* ℝ, 0 < v (a : E) := by
  intro v
  let j : E →+* ℂ := Complex.ofRealHom.comp v
  letI : Algebra E ℂ := j.toAlgebra
  let χ : F →ₐ[E] ℂ := IsAlgClosed.lift
  let e := harrisCenterScalarEquiv (E := E) (F := F) ℝ
  let f := realCenterEvaluation χ.toRingHom
  obtain ⟨g, hg⟩ := s.real_factor
  let z := f (e (harrisRelativeNorm D ℝ (g : ℝ ⊗[ℚ] A)))
  have h := congrArg (fun x => f (e (harrisRelativeNorm D ℝ x))) hg
  simp only [map_mul, harrisRelativeNorm_diagonal, ha, harrisRelativeNorm_involution] at h
  have hconj : f (e (tensorConj E F (E ⊗[ℚ] ℝ) (harrisRelativeNorm D ℝ (g : ℝ ⊗[ℚ] A)))) =
      star z :=
    (congrArg f (harrisCenterScalarEquiv_conj (E := E) (F := F) ℝ _)).trans
      (realCenterEvaluation_conj (E := E) χ.toRingHom _)
  rw [hconj] at h
  change f (e ((algebraMap E F (a : E)) ⊗ₜ[E] (1 : E ⊗[ℚ] ℝ))) = z * star z at h
  have hl : f (e ((algebraMap E F (a : E)) ⊗ₜ[E] (1 : E ⊗[ℚ] ℝ))) =
      (v (a : E) : ℂ) := by
    rw [Algebra.TensorProduct.one_def, harrisCenterScalarEquiv_tmul, one_smul]
    change (1 : ℂ) * χ (algebraMap E F (a : E)) = _
    rw [one_mul, χ.commutes]
    rfl
  rw [hl, Complex.star_def, Complex.mul_conj] at h
  have hne : z ≠ 0 :=
    (((g.isUnit.map (harrisRelativeNorm D ℝ).toMonoidHom).map e.toMonoidHom).map
      f.toMonoidHom).ne_zero
  rw [Complex.ofReal_injective h]
  exact Complex.normSq_pos.mpr hne

/-- A positive scalar has a central real square root in the actual algebra.
The extended involution fixes the root. -/
theorem exists_harrisRealCentralSquareRoot (a : Eˣ) (ha : ∀ v : E →+* ℝ, 0 < v (a : E)) :
    ∃ x : (ℝ ⊗[ℚ] A)ˣ, (σ).baseChange ℝ (x : ℝ ⊗[ℚ] A) = x ∧
      (∀ y : ℝ ⊗[ℚ] A, Commute (x : ℝ ⊗[ℚ] A) y) ∧
      (x : ℝ ⊗[ℚ] A) * (x : ℝ ⊗[ℚ] A) =
        (1 : ℝ) ⊗ₜ[ℚ] algebraMap E A (a : E) := by
  let e := TotallyReal.tensorEquiv E
  let v : ((E →+* ℝ) → ℝ)ˣ := MulEquiv.piUnits.symm fun t =>
    Units.mk0 (√(t (a : E))) (Real.sqrt_pos.mpr (ha t)).ne'
  let b := Units.map e.symm.toMonoidHom v
  let i := harrisFixedCenterMap (E := E) (A := A) ℝ
  refine ⟨Units.map i.toMonoidHom b, harrisFixedCenterMap_fixed D ℝ b,
    harrisFixedCenterMap_commute (A := A) ℝ (b : ℝ ⊗[ℚ] E), ?_⟩
  have hb : (b : ℝ ⊗[ℚ] E) * (b : ℝ ⊗[ℚ] E) = (1 : ℝ) ⊗ₜ[ℚ] (a : E) := by
    apply e.injective
    have h : e (b : ℝ ⊗[ℚ] E) = (v : (E →+* ℝ) → ℝ) := e.apply_symm_apply _
    rw [map_mul, h]
    funext t
    change √(t (a : E)) * √(t (a : E)) = _
    rw [Real.mul_self_sqrt (ha t).le, TotallyReal.tensorEquiv_tmul, one_mul]
  change i (b : ℝ ⊗[ℚ] E) * i (b : ℝ ⊗[ℚ] E) = _
  rw [← map_mul, hb]
  rfl

/-- The factor for a central representative can be chosen in the center
of the actual finite-adelic algebra. -/
theorem exists_harrisFiniteCentralFactor (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    ∃ (c : Afˣ) (g : (Af ⊗[ℚ] A)ˣ),
      (1 : Af) ⊗ₜ[ℚ] algebraMap E A (a.val : E) =
        algebraMap Af (Af ⊗[ℚ] A) (c : Af) * (g : Af ⊗[ℚ] A) * ((σ).baseChange Af) g ∧
      ∀ y : Af ⊗[ℚ] A, Commute (g : Af ⊗[ℚ] A) y := by
  obtain ⟨c, z, hz⟩ := a.property.2
  let e := harrisCenterScalarEquiv (E := E) (F := F) Af
  let i := harrisCenterMap (E := E) (F := F) (A := A) Af
  let j := i.comp e.symm.toAlgHom
  refine ⟨c, Units.map j.toMonoidHom z, ?_, ?_⟩
  swap
  · intro y
    exact harrisCenterMap_commute Af (e.symm (z : CF)) y
  have h := congrArg j hz
  have hj (b : CF) :
      j b = Algebra.TensorProduct.map (AlgHom.id ℚ Af) (IsScalarTower.toAlgHom ℚ F A) b := by
    change Algebra.TensorProduct.map (AlgHom.id ℚ Af)
      (IsScalarTower.toAlgHom ℚ F A) (e (e.symm b)) = _
    rw [e.apply_symm_apply]
  have hconj : j (harrisFiniteCenterConjugation (E := E) (F := F) (z : CF)) =
      (σ).baseChange Af (j z) := by
    have h' := harrisCenterScalarEquiv_conj (E := E) (F := F) Af (e.symm (z : CF))
    change e (tensorConj E F Ef (e.symm (z : CF))) =
      harrisFiniteCenterConjugation (E := E) (F := F) (e (e.symm (z : CF))) at h'
    rw [e.apply_symm_apply] at h'
    change i (e.symm (harrisFiniteCenterConjugation (E := E) (F := F) (z : CF))) =
      (σ).baseChange Af (i (e.symm (z : CF)))
    rw [← h', e.symm_apply_apply, harrisCenterMap_conj]
  have hdiag :
      j ((1 : Af) ⊗ₜ[ℚ] algebraMap E F (a.val : E)) =
        (1 : Af) ⊗ₜ[ℚ] algebraMap E A (a.val : E) := by
    rw [hj, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      ← IsScalarTower.algebraMap_apply]
  have hscalar : j (algebraMap Af CF (c : Af)) = algebraMap Af (Af ⊗[ℚ] A) (c : Af) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      hj, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    rfl
  rw [map_mul, map_mul, hconj, hdiag, hscalar] at h
  exact h

/-- A totally positive scalar with the stipulated finite-adelic norm class
gives an actual locally standard regular form. -/
def harrisCentralForm (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    LocallyStandardRegularForm σ where
  unit := Units.map (algebraMap E A).toMonoidHom a.val
  symmetric := by
    change D.involution (algebraMap E A (a.val : E)) = _
    rw [AlgebraInvolution.apply_algebraMap]
    rfl
  real_factor := by
    obtain ⟨x, hx, _, hx2⟩ := exists_harrisRealCentralSquareRoot D a.val a.property.1
    exact ⟨x, hx2.symm.trans (congrArg (fun y : ℝ ⊗[ℚ] A => (x : ℝ ⊗[ℚ] A) * y) hx).symm⟩
  finite_factor := by
    obtain ⟨c, g, hg, _⟩ := exists_harrisFiniteCentralFactor D a
    exact ⟨c, g, hg⟩

@[simp] theorem harrisCentralForm_unit (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    ((harrisCentralForm D a).unit : A) = algebraMap E A (a.val : E) := rfl

/-- In odd degree the descended reduced norm of a locally standard form
satisfies the finite-adelic condition for a central representative. -/
theorem LocallyStandardRegularForm.fieldNorm_center (s : LocallyStandardRegularForm σ)
    (hn : Odd n) (a : Eˣ) (ha : harrisFieldNorm D (s.unit : A) = algebraMap E F (a : E)) :
    ∃ (c : Afˣ) (z : CFˣ),
      (1 : Af) ⊗ₜ[ℚ] (algebraMap E F (a : E)) =
        algebraMap Af CF (c : Af) * (z : CF) *
          harrisFiniteCenterConjugation (E := E) (F := F) (z : CF) := by
  obtain ⟨c, z, hz⟩ := s.finite_norm_factor D
  obtain ⟨k, hk⟩ := hn
  let i : Af →ₐ[ℚ] Ef := Algebra.TensorProduct.includeRight
  let j : Ef →ₐ[E] Ff := Algebra.TensorProduct.includeRight
  let d := Units.map (j.toMonoidHom.comp i.toMonoidHom) c
  let e := harrisCenterScalarEquiv (E := E) (F := F) Af
  have h₀ : tensorConj E F Ef (d : Ff) = d := by
    change tensorConj E F Ef ((1 : F) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (c : Af))) = _
    rw [tensorConj_tmul, map_one]
    rfl
  have h₁ : e (d : Ff) = algebraMap Af CF (c : Af) := by
    change e ((1 : F) ⊗ₜ[E] ((1 : E) ⊗ₜ[ℚ] (c : Af))) = _
    rw [harrisCenterScalarEquiv_tmul, one_smul]
    rfl
  let z₀ := d ^ k * z
  have h :
      (algebraMap E F (a : E)) ⊗ₜ[E] (1 : Ef) =
        (d : Ff) * (z₀ : Ff) * tensorConj E F Ef (z₀ : Ff) := by
    rw [harrisRelativeNorm_diagonal, ha] at hz
    change _ = (d : Ff) ^ n * (z : Ff) * tensorConj E F Ef z at hz
    rw [hz, hk, Nat.two_mul, pow_succ, pow_add]
    simp only [z₀, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, h₀]
    ring
  refine ⟨c, Units.map e.toMonoidHom z₀, ?_⟩
  have h' := congrArg e h
  rw [map_mul, map_mul, h₁, harrisCenterScalarEquiv_conj] at h'
  simp only [e, Algebra.TensorProduct.one_def, harrisCenterScalarEquiv_tmul, one_smul] at h'
  exact h'

end Langlands.Shimura.PEL
