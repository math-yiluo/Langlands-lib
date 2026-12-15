import Langlands.Endoscopy.Parameter.WeilDelignePair
import Langlands.Endoscopy.Parameter.PadicNorm
import Langlands.LocalFactor.CommonClosureWeilDeligne
import Langlands.Weil.Representation.DualClasses
import Langlands.WeilDeligne.Dual

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) {N : ℕ}

/-- Artin norm on the subgroup, by restriction from the base. -/
def artinNorm : WeilNorm (weilSubgroup F E) where
  norm := { toMonoidHom := (padicNorm F).norm.toMonoidHom.comp (weilSubgroup F E).subtype
            continuous_toFun := (padicNorm F).norm.continuous.comp continuous_subtype_val }
  positive w := (padicNorm F).positive w.val

/-- The inverse norm, for the geometric Frobenius convention. -/
def geometricNorm : WeilNorm (weilSubgroup F E) where
  norm := { toFun := fun w => (artinNorm F E).norm w⁻¹
            map_one' := by simp
            map_mul' := by intro w t; simp [mul_comm]
            continuous_toFun := (artinNorm F E).norm.continuous.comp continuous_inv }
  positive w := (artinNorm F E).positive w⁻¹

theorem geometricNorm_spec (w : weilSubgroup F E) :
    ((normCharacter F E).toMonoidHom w : ℂ) = ((geometricNorm F E).norm w : ℂ) := by
  change (Weil.Local.localNormCharacter F w.val : ℂ) = ((padicNorm F).norm (w.val)⁻¹ : ℂ)
  rw [padicNorm_complex, map_inv, Units.val_inv_eq_inv_val, inv_inv]

variable (φ ψ : LRep nonarchimedean (weilSubgroup F E) N)

/-- The infinitesimal parameter of Lemma 1.7.3. -/
abbrev artinLambda := wdWeil (artinNorm F E) φ

/-- Geometric norm specialization before taking the contragredient. -/
def geometricPair : Pair.{u,v} F E :=
  wdPair (geometricNorm F E) φ (wdCoordinates.{max u v} N) (normCharacter F E).toMonoidHom
    (geometricNorm_spec F E)

/-- Contragredient specialization for evaluating Artin-convention factors
with a geometric Frobenius. -/
def artinFactorPair : Pair.{u,v} F E := (geometricPair.{u,v} F E φ).dual

theorem artinFactorPair_continuous :
    (artinFactorPair.{u,v} F E φ).toFiniteRepresentation.IsContinuous := by
  apply (FiniteRepresentation.isContinuous_dual_iff _).mpr
  exact wdPair_continuous _ _ _ _ _

/-- The Weyl representative interchanging the two eigenlines of the diagonal. -/
def normReversal : SL₂ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

open Matrix.SpecialLinearGroup in
theorem normReversal_diagonal (w : weilSubgroup F E) :
    normReversal * (geometricNorm F E).diagonal w = (artinNorm F E).diagonal w * normReversal := by
  have e : (geometricNorm F E).half w = ((artinNorm F E).half w)⁻¹ :=
    map_inv (artinNorm F E).half w
  apply Subtype.ext
  rw [coe_mul, coe_mul]
  have d (ν : WeilNorm (weilSubgroup F E)) : (ν.diagonal w).val =
      !![(ν.half w : ℂ), 0; 0, (ν.half w : ℂ)⁻¹] :=
    diag2_coe' (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne')
  rw [d, d, e, Complex.ofReal_inv, inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [normReversal, Matrix.mul_apply, Fin.sum_univ_two]

abbrev reversalMatrix := φ.val (1, normReversal)

theorem reversalMatrix_mul (w : weilSubgroup F E) :
    reversalMatrix F E φ * wdWeil (geometricNorm F E) φ w =
      artinLambda F E φ w * reversalMatrix F E φ := by
  change φ.val _ * φ.val (w, _) = φ.val (w, _) * φ.val _
  rw [← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (show 1 * w = w * 1 by simp) (normReversal_diagonal F E w)

/-- Intertwining the Artin infinitesimal parameters suffices for the
underlying Weil isomorphism used in the gamma quotient. -/
def artinFactorWeilEquiv (g : ComplexGL N)
    (hg : ∀ w, g * artinLambda F E φ w = artinLambda F E ψ w * g) :
    FiniteRepresentation.Equiv (artinFactorPair.{u,v} F E φ).toFiniteRepresentation
      (artinFactorPair.{u,v} F E ψ).toFiniteRepresentation := by
  let b := (reversalMatrix F E ψ)⁻¹ * (g * reversalMatrix F E φ)
  have hb (w : weilSubgroup F E) : b * wdWeil (geometricNorm F E) φ w =
      wdWeil (geometricNorm F E) ψ w * b := by
    apply mul_left_cancel (a := reversalMatrix F E ψ)
    rw [← mul_assoc, ← mul_assoc _ (wdWeil (geometricNorm F E) ψ w), reversalMatrix_mul, mul_assoc (artinLambda _ _ ψ w)]
    simp only [b, mul_inv_cancel_left]
    rw [mul_assoc, reversalMatrix_mul, ← mul_assoc, hg, mul_assoc]
  let e := wdCoordinates.{max u v} N
  have f : FiniteRepresentation.Equiv (geometricPair.{u,v} F E φ).toFiniteRepresentation
      (geometricPair.{u,v} F E ψ).toFiniteRepresentation := by
    apply Representation.Equiv.mk (LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map e.toMonoidHom b))
    intro w
    change e b.val * e (wdWeil (geometricNorm F E) φ w).val =
      e (wdWeil (geometricNorm F E) ψ w).val * e b.val
    rw [← map_mul, ← map_mul]
    exact congrArg e (congrArg Units.val (hb w))
  exact FiniteRepresentation.dualEquiv f.symm

end Langlands.Endoscopy.Parameter
